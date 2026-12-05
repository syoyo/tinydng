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
  for i in List.range n do
    let pos := entriesStart + i * stride
    let e ← parseEntryRow doc pos stride inlineCap
      { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
    if e.typeSize == 0 then continue
    st ← applyEntry doc ifdIndex st e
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
    let rows := if st.hasRows && st.image.rowsPerStrip != 0 then st.image.rowsPerStrip else st.image.height
    st := { st with image := { st.image with rowsPerStrip := rows } }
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

def parseDocument (data : ByteArray) : Except Error Document := do
  let h ← parseHeader data
  let base : Document := { data, bigEndian := h.bigEndian, bigtiff := h.bigtiff }
  let mut s : DocState := {}
  if h.firstIfd != 0 then s := enqueue s h.firstIfd 0
  while s.queue.size > 0 do
    let (off, depth) := s.queue[0]!
    s := { s with queue := s.queue.extract 1 s.queue.size }
    if off == 0 || off >= data.size then continue
    if s.visited.contains off then continue
    if s.ifdSeq >= 1024 then
      throw { status := .unsupported, stage := .ifd, ifd := s.ifdSeq.toUInt32,
              message := "too many IFDs" }
    s := { s with visited := s.visited.push off }
    let st ← parseIFD base off s.ifdSeq.toUInt32
    s := { s with ifdSeq := s.ifdSeq + 1 }
    if depth < 8 then
      for soff in st.subIFDs do
        if s.queue.size < (1 <<< 20) then s := enqueue s soff (depth + 1)
    if st.nextIFD != 0 && s.queue.size < (1 <<< 20) then
      s := enqueue s st.nextIFD depth
    if st.hasWidth && st.hasHeight then
      if s.images.size >= 1024 then
        throw { status := .unsupported, stage := .ifd, ifd := s.ifdSeq.toUInt32,
                message := "too many images" }
      s := { s with images := s.images.push st.image }
  if s.images.size == 0 then
    throw { status := .parse, stage := .ifd, message := "no image IFDs found" }
  let doc := { base with images := s.images, exif := s.images[0]! |>.exif }
  return doc

end Dng
