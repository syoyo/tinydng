import Dng.Geometry

/-!
# IFD and document traversal

Breadth-first traversal of the IFD graph: the first IFD, then per-IFD
SubIFDs (bounded depth) and the next-IFD chain, with a visited set and the
`max_images` / `max_ifd_depth` caps used by `tinydng v3`.
-/

namespace Dng

/-- Parse the metadata entries of an EXIF IFD into an existing image. -/
def parseExifInto (doc : Document) (off : Nat) (ifdIndex : UInt32)
    (img : ImageInfo) : Except Error ImageInfo := do
  if off >= doc.data.size then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
            offset := off.toUInt64, message := "EXIF IFD out of range" }
  let r : Reader := { data := doc.data, pos := off,
                      endian := if doc.bigEndian then .big else .little }
  let n : Nat ←
    if doc.bigtiff then
      let some (v, _) := r.readU64
        | throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
                  offset := off.toUInt64, message := "EXIF IFD count out of range" }
      pure v.toNat
    else
      let some (v, _) := r.readU16
        | throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
                  offset := off.toUInt64, message := "EXIF IFD count out of range" }
      pure v.toNat
  if n > 4096 then
    throw { status := .unsupported, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
            offset := off.toUInt64, message := "too many EXIF entries" }
  let countSize := if doc.bigtiff then 8 else 2
  let stride := if doc.bigtiff then 20 else 12
  let inlineCap := if doc.bigtiff then 8 else 4
  let ptrSize := if doc.bigtiff then 8 else 4
  let entriesStart := off + countSize
  if entriesStart + n * stride + ptrSize > doc.data.size then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
            offset := entriesStart.toUInt64, message := "EXIF IFD entry table out of range" }
  let mut out := img
  for i in List.range n do
    let pos := entriesStart + i * stride
    let e ← parseEntryRow doc pos stride inlineCap
      { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
    if e.typeSize == 0 then continue
    out ← applyDngTag doc ifdIndex out e
  return out

/-- The IFD entry loop: parse each entry row and apply it to the accumulating
`ParsedIFD`.  Hoisted from `parseIFD` so proofs can reason about the loop as a
named function (behaviour identical to the inline `for` loop). -/
def parseIFDEntries (doc : Document) (ifdIndex : UInt32)
    (entriesStart stride inlineCap n : Nat) (st0 : ParsedIFD) : Except Error ParsedIFD :=
  forIn (List.range n) st0 (fun i st => do
    let pos := entriesStart + i * stride
    let e ← parseEntryRow doc pos stride inlineCap
      { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
    if e.typeSize == 0 then pure (ForInStep.yield st)
    else do
      let st ← applyEntry doc ifdIndex st e
      pure (ForInStep.yield st))

def parseIFD (doc : Document) (off : Nat) (ifdIndex : UInt32)
    : Except Error ParsedIFD := do
  if off >= doc.data.size then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex,
            offset := off.toUInt64, message := "IFD offset out of range" }
  let r : Reader := { data := doc.data, pos := off,
                      endian := if doc.bigEndian then .big else .little }
  let n : Nat ←
    if doc.bigtiff then
      let some (v, _) := r.readU64
        | throw { status := .bounds, stage := .ifd, ifd := ifdIndex,
                  offset := off.toUInt64, message := "IFD count out of range" }
      pure v.toNat
    else
      let some (v, _) := r.readU16
        | throw { status := .bounds, stage := .ifd, ifd := ifdIndex,
                  offset := off.toUInt64, message := "IFD count out of range" }
      pure v.toNat
  if n > 4096 then
    throw { status := .unsupported, stage := .ifd, ifd := ifdIndex,
            offset := off.toUInt64, message := "too many IFD entries" }
  let countSize := if doc.bigtiff then 8 else 2
  let stride := if doc.bigtiff then 20 else 12
  let inlineCap := if doc.bigtiff then 8 else 4
  let ptrSize := if doc.bigtiff then 8 else 4
  let entriesStart := off + countSize
  if entriesStart + n * stride + ptrSize > doc.data.size then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex,
            offset := entriesStart.toUInt64, message := "IFD entry table out of range" }
  let mut st : ParsedIFD := {}
  st ← parseIFDEntries doc ifdIndex entriesStart stride inlineCap n st
  let nextPos := entriesStart + n * stride
  let next : Nat :=
    if doc.bigtiff then
      (decU64 doc.bigEndian (doc.data.extract nextPos (nextPos + 8)) 0).toNat
    else
      (decU32 doc.bigEndian (doc.data.extract nextPos (nextPos + 4)) 0).toNat
  st := { st with nextIFD := next }
  if let some exifOff := st.exifIfdOffset then
    let img ← parseExifInto doc exifOff ifdIndex st.image
    st := { st with image := img }
  if st.hasWidth && st.hasHeight then
    let segs ← buildSegments doc ifdIndex st
    st := { st with image := { st.image with
             bitsPerSampleDecoded := st.image.bitsPerSample,
             segments := segs,
             jpegByteCount := st.jpegIfByteCount } }
  return st

structure DocState where
  images : Array ImageInfo := #[]
  visited : Array Nat := #[]
  queue : Array (Nat × Nat) := #[]
  ifdSeq : Nat := 0
  deriving Inhabited

def enqueue (s : DocState) (off depth : Nat) : DocState :=
  { s with queue := s.queue.push (off, depth) }

/-- Enqueue a parsed IFD's SubIFDs, bounded by the queue cap.  Hoisted from
`parseDocumentStep` so proofs can reason about the fold as a named function
(behaviour identical to the inline `foldl`). -/
def enqueueSubIFDs (s : DocState) (depth : Nat) (subIFDs : Array Nat) : DocState :=
  subIFDs.foldl (fun s soff =>
    if s.queue.size < (1 <<< 20) then enqueue s soff (depth + 1) else s) s

/-- The post-`parseIFD` tail of `parseDocumentStep`: enqueue the SubIFDs and
the next-IFD (queue-cap bounded), then push the image if the IFD has
dimensions.  Hoisted so proofs reason about a named function (behaviour
identical to the inline tail). -/
def stepFinish (s : DocState) (depth : Nat) (st : ParsedIFD) :
    Except Error (Option DocState) := do
  let s := if depth < 8 then enqueueSubIFDs s depth st.subIFDs else s
  let s := if st.nextIFD != 0 && s.queue.size < (1 <<< 20) then
    enqueue s st.nextIFD depth else s
  if st.hasWidth && st.hasHeight then
    if s.images.size >= 1024 then
      throw { status := .unsupported, stage := .ifd, ifd := s.ifdSeq.toUInt32,
              message := "too many images" }
    return some { s with images := s.images.push st.image }
  else
    return some s

def parseDocumentStep (base : Document) (s : DocState) : Except Error (Option DocState) := do
  if s.queue.size == 0 then return none
  let (off, depth) := s.queue[0]!
  let s := { s with queue := s.queue.extract 1 s.queue.size }
  if off == 0 || off >= base.data.size then return some s
  if s.visited.contains off then return some s
  if s.ifdSeq >= 1024 then
    throw { status := .unsupported, stage := .ifd, ifd := s.ifdSeq.toUInt32,
            message := "too many IFDs" }
  let s := { s with visited := s.visited.push off }
  let st ← parseIFD base off s.ifdSeq.toUInt32
  let s := { s with ifdSeq := s.ifdSeq + 1 }
  stepFinish s depth st

def parseDocumentLoop (base : Document) : Nat → DocState → Except Error DocState
  | 0, s =>
    if s.queue.size == 0 then pure s
    else throw { status := .unsupported, stage := .ifd, message := "IFD traversal fuel exhausted" }
  | fuel + 1, s => do
    match ← parseDocumentStep base s with
    | none => pure s
    | some s' => parseDocumentLoop base fuel s'

def parseDocument (data : ByteArray) : Except Error Document := do
  let h ← parseHeader data
  let base : Document := { data, bigEndian := h.bigEndian, bigtiff := h.bigtiff }
  let s0 : DocState := if h.firstIfd != 0 then enqueue {} h.firstIfd 0 else {}
  -- fuel: enough for every byte-offset visit plus bounded queue operations
  let fuel := data.size + 2049
  let s ← parseDocumentLoop base fuel s0
  if s.images.size == 0 then
    throw { status := .parse, stage := .ifd, message := "no image IFDs found" }
  let doc := { base with images := s.images, exif := s.images[0]! |>.exif }
  return doc

end Dng
