import Dng.Basic
import Dng.Tags
import Dng.Format

/-!
# TIFF / BigTIFF container reader

This module mirrors the container layer of `tinydng v3`: byte-order and
BigTIFF header validation, IFD entry decoding with checked offset arithmetic,
and the breadth-first IFD traversal (next-IFD chain plus SubIFDs) with a visited
set.  Field payloads stay as raw bytes until a typed accessor is applied.
-/

namespace Dng

open Reader

/-! ## Header -/

structure Header where
  bigEndian : Bool
  bigtiff : Bool
  firstIfd : Nat
  deriving Repr, Inhabited

def parseHeader (data : ByteArray) : Except Error Header := do
  if data.size < 8 then
    throw { status := .parse, stage := .header, offset := 0,
            message := "buffer too small for TIFF header" }
  let b0 := data.get! 0
  let b1 := data.get! 1
  let bigEndian ←
    if b0 == 0x49 && b1 == 0x49 then pure false
    else if b0 == 0x4D && b1 == 0x4D then pure true
    else throw { status := .parse, stage := .header, offset := 0,
                 message := "not a TIFF signature" }
  let r : Reader := { data, endian := if bigEndian then .big else .little }
  let some (version, _) := setPos r 2 |>.readU16
    | throw { status := .parse, stage := .header, offset := 2,
              message := "failed reading TIFF version" }
  if version == 42 then
    let some (f, _) := setPos r 4 |>.readU32
      | throw { status := .parse, stage := .header, offset := 4,
                message := "failed reading first IFD offset" }
    return { bigEndian, bigtiff := false, firstIfd := f.toNat }
  else if version == 43 then
    let some (offSize, _) := setPos r 4 |>.readU16
      | throw { status := .parse, stage := .header, offset := 4,
                message := "invalid BigTIFF header" }
    let some (reserved, _) := setPos r 6 |>.readU16
      | throw { status := .parse, stage := .header, offset := 4,
                message := "invalid BigTIFF header" }
    let some (f, _) := setPos r 8 |>.readU64
      | throw { status := .parse, stage := .header, offset := 4,
                message := "invalid BigTIFF header" }
    if offSize != 8 || reserved != 0 then
      throw { status := .parse, stage := .header, offset := 4,
              message := "invalid BigTIFF header" }
    return { bigEndian, bigtiff := true, firstIfd := f.toNat }
  else
    throw { status := .parse, stage := .header, offset := 2,
            message := s!"unsupported TIFF version {version}" }

/-- Quick format predicate (header only), mirroring `tinydng_is_dng_memory`
for TIFF/DNG inputs (PSD is outside this specification's scope). -/
def isDngHeader (data : ByteArray) : Bool :=
  if data.size < 4 then false
  else
    let b0 := data.get! 0
    let b1 := data.get! 1
    let ver :=
      if b0 == 0x49 && b1 == 0x49 then
        (data.get! 2).toUInt16 ||| ((data.get! 3).toUInt16 <<< 8)
      else if b0 == 0x4D && b1 == 0x4D then
        ((data.get! 2).toUInt16 <<< 8) ||| (data.get! 3).toUInt16
      else 0
    (b0 == 0x49 && b1 == 0x49 || b0 == 0x4D && b1 == 0x4D) &&
      (ver == 42 || ver == 43)

/-! ## IFD entries -/

structure Entry where
  tag : UInt16
  typ : UInt16
  count : UInt64
  typeSize : Nat
  /-- absolute offset of the value bytes (inline value field or external) -/
  dataOff : Nat
  /-- number of value bytes that fit in the entry's inline slot -/
  inlineCap : Nat
  deriving Repr, Inhabited

def Entry.payload (e : Entry) (doc : Document) : Option ByteArray :=
  if e.typeSize == 0 then none
  else
    let nbytes := e.count.toNat * e.typeSize
    if e.dataOff + nbytes ≤ doc.data.size then
      some (doc.data.extract e.dataOff (e.dataOff + nbytes))
    else none

def decU16 (big : Bool) (b : ByteArray) (i : Nat) : UInt16 :=
  let x0 : UInt16 := (b.get! i).toUInt16
  let x1 : UInt16 := (b.get! (i + 1)).toUInt16
  if big then (x0 <<< 8) ||| x1 else x0 ||| (x1 <<< 8)

def decU32 (big : Bool) (b : ByteArray) (i : Nat) : UInt32 :=
  let x0 : UInt32 := (b.get! i).toUInt32
  let x1 : UInt32 := (b.get! (i + 1)).toUInt32
  let x2 : UInt32 := (b.get! (i + 2)).toUInt32
  let x3 : UInt32 := (b.get! (i + 3)).toUInt32
  if big then
    (x0 <<< 24) ||| (x1 <<< 16) ||| (x2 <<< 8) ||| x3
  else
    x0 ||| (x1 <<< 8) ||| (x2 <<< 16) ||| (x3 <<< 24)

def decU64 (big : Bool) (b : ByteArray) (i : Nat) : UInt64 :=
  let x0 : UInt64 := (b.get! i).toUInt64
  let x1 : UInt64 := (b.get! (i + 1)).toUInt64
  let x2 : UInt64 := (b.get! (i + 2)).toUInt64
  let x3 : UInt64 := (b.get! (i + 3)).toUInt64
  let x4 : UInt64 := (b.get! (i + 4)).toUInt64
  let x5 : UInt64 := (b.get! (i + 5)).toUInt64
  let x6 : UInt64 := (b.get! (i + 6)).toUInt64
  let x7 : UInt64 := (b.get! (i + 7)).toUInt64
  if big then
    (x0 <<< 56) ||| (x1 <<< 48) ||| (x2 <<< 40) ||| (x3 <<< 32) |||
    (x4 <<< 24) ||| (x5 <<< 16) ||| (x6 <<< 8) ||| x7
  else
    x0 ||| (x1 <<< 8) ||| (x2 <<< 16) ||| (x3 <<< 24) |||
    (x4 <<< 32) ||| (x5 <<< 40) ||| (x6 <<< 48) ||| (x7 <<< 56)

/-- Unsigned widening of a TIFF element, mirroring `td_val_uint_buf`.
Reads the requested element directly (C reads by offset, not by validating the
whole declared count first). -/
def Entry.uintAt (e : Entry) (doc : Document) (i : Nat) : Option UInt64 := do
  if e.typeSize == 0 then none else
  let off := e.dataOff + i * e.typeSize
  let b := doc.data
  if off + e.typeSize > b.size then none else
  let big := doc.bigEndian
  match e.typ with
  | 1 | 2 | 7 => some (b.get! off).toUInt64
  | 3 => some (decU16 big b off).toUInt64
  | 4 | 13 => some (decU32 big b off).toUInt64
  | 16 | 18 | 17 => some (decU64 big b off)
  | _ => none

/-- Signed integer widening for the real fallback. -/
def Entry.intAt (e : Entry) (doc : Document) (i : Nat) : Option Int := do
  if e.typeSize == 0 then none else
  let off := e.dataOff + i * e.typeSize
  let b := doc.data
  if off + e.typeSize > b.size then none else
  let big := doc.bigEndian
  match e.typ with
  | 6 =>
      let v := (b.get! off).toNat
      some (if v ≥ 128 then (v : Int) - 256 else (v : Int))
  | 8 =>
      let v := (decU16 big b off).toNat
      some (if v ≥ 0x8000 then (v : Int) - 0x10000 else (v : Int))
  | 9 =>
      let v := (decU32 big b off).toNat
      some (if v ≥ 0x80000000 then (v : Int) - 0x100000000 else (v : Int))
  | 17 =>
      let v := (decU64 big b off).toInt64
      some v.toInt
  | _ => none

/-- Real-valued read, mirroring `td_read_reals` / `td_r_val_real`. -/
def Entry.realAt (e : Entry) (doc : Document) (i : Nat) : Option Float := do
  if e.typeSize == 0 then none else
  let off := e.dataOff + i * e.typeSize
  let b := doc.data
  if off + e.typeSize > b.size then none else
  let big := doc.bigEndian
  match e.typ with
  | 5 =>
      let num := (decU32 big b off).toNat
      let den := (decU32 big b (off + 4)).toNat
      some (if den == 0 then 0 else (num.toFloat / den.toFloat))
  | 10 =>
      let num := (decU32 big b off).toInt32
      let den := (decU32 big b (off + 4)).toInt32
      some (if den == 0 then 0 else (Float.ofInt num.toInt / Float.ofInt den.toInt))
  | 11 =>
      some (Float32.ofBits (decU32 big b off)).toFloat
  | 12 =>
      some (Float.ofBits (decU64 big b off))
  | 6 | 8 | 9 | 17 =>
      match e.intAt doc i with
      | some v => some (Float.ofInt v)
      | none => none
  | _ =>
      match e.uintAt doc i with
      | some v => some (Float.ofNat v.toNat)
      | none => none

def collectOpt (n : Nat) (f : Nat → Option α) : Option (Array α) :=
  (List.range n).foldl
    (fun acc i => acc.bind fun a => (f i).map (fun v => a.push v))
    (some #[])

def Entry.uints (e : Entry) (doc : Document) (max : Nat) : Option (Array UInt64) :=
  if e.count.toNat == 0 then some #[]
  else
    let n := min e.count.toNat max
    collectOpt n (e.uintAt doc)

def Entry.reals (e : Entry) (doc : Document) (max : Nat) : Option (Array Float) :=
  if e.count.toNat == 0 then some #[]
  else
    let n := min e.count.toNat max
    collectOpt n (e.realAt doc)

def Entry.stringBytes (e : Entry) (doc : Document) : Option ByteArray :=
  if e.count.toNat == 0 then none else e.payload doc

/-! ## Single-entry row decode -/

def parseEntryRow (doc : Document) (pos : Nat) (stride inlineCap : Nat)
    (r : Reader) : Except Error Entry := do
  let some (row, _) := r.readBytes stride
    | throw { status := .bounds, stage := .ifd, offset := pos.toUInt64,
              message := "failed reading IFD entry" }
  let tag := decU16 doc.bigEndian row 0
  let typ := decU16 doc.bigEndian row 2
  let count : UInt64 :=
    if doc.bigtiff then decU64 doc.bigEndian row 4
    else (decU32 doc.bigEndian row 4).toUInt64
  let ts := tiffTypeSize typ
  if ts == 0 then
    return { tag, typ, count, typeSize := 0, dataOff := pos + (if doc.bigtiff then 12 else 8), inlineCap := inlineCap }
  if count.toNat > (2 ^ 64 - 1) / ts then
    throw { status := .bounds, stage := .ifd, offset := pos.toUInt64,
            message := "value byte size overflow" }
  let dataBytes := count.toNat * ts
  let dataOff ←
    if dataBytes ≤ inlineCap then
      pure (pos + (if doc.bigtiff then 12 else 8))
    else if doc.bigtiff then
      pure (decU64 doc.bigEndian row 12).toNat
    else
      pure (decU32 doc.bigEndian row 8).toNat
  return { tag, typ, count, typeSize := ts, dataOff, inlineCap }

/-! ## Parsed IFD -/

structure ParsedIFD where
  image : ImageInfo := {}
  hasWidth : Bool := false
  hasHeight : Bool := false
  hasBps : Bool := false
  hasSpp : Bool := false
  hasCompression : Bool := false
  hasRows : Bool := false
  hasTileWidth : Bool := false
  hasTileLength : Bool := false
  stripOffsets : Array UInt64 := #[]
  stripByteCounts : Array UInt64 := #[]
  tileOffsets : Array UInt64 := #[]
  tileByteCounts : Array UInt64 := #[]
  jpegIfOffset : UInt64 := 0
  jpegIfByteCount : UInt64 := 0
  exifIfdOffset : Option Nat := none
  subIFDs : Array Nat := #[]
  nextIFD : Nat := 0
  deriving Inhabited

/-! ## Metadata tag semantics -/

def mergeFixed (old : Array α) (newVals : Array α) (n : Nat) (d : α) [Inhabited α] : Array α :=
  let old := pad old n d
  (List.range n).foldl
    (fun a i => if i < newVals.size then a.set! i (newVals[i]!) else a)
    old

def ratPair (e : Entry) (doc : Document) : Option (Int32 × Int32) :=
  if e.typ == 5 || e.typ == 10 then
    match e.payload doc with
    | some p =>
        if p.size ≥ 8 then
          some ((decU32 doc.bigEndian p 0).toInt32,
                (decU32 doc.bigEndian p 4).toInt32)
        else none
    | none => none
  else none

/-! ## Opcode lists (gainmap / warp / vignette) -/

/-- Maximum number of opcodes accepted in one list (`TD_MAX_OPCODES`). -/
def maxOpcodes : Nat := 64
/-- Maximum gain-map item count (`TD_MAX_GAINMAP_ITEMS`). -/
def maxGainmapItems : Nat := 4 * 1024 * 1024

/-- Big-endian `f32` read from `off` (opcode data is always big-endian). -/
def readF32BE (p : ByteArray) (off : Nat) : Float :=
  Float32.ofBits (decU32 true p off) |>.toFloat
/-- Big-endian `f64` read from `off`. -/
def readF64BE (p : ByteArray) (off : Nat) : Float :=
  Float.ofBits (decU64 true p off)

/-- Handle the typed payload of a single opcode (warp/vignette/gainmap),
appending to the corresponding array.  Only touches `warps`/`vignettes`/
`gainmaps`, never `opcodes`. -/
def applyOpcodeExtra (p : ByteArray) (listIndex : UInt32) (id : UInt32)
    (off nbytes : Nat) (acc : ImageInfo) : ImageInfo :=
  if id == 1 then
    let n := (decU32 true p off).toNat
    if 1 ≤ n ∧ n ≤ 4 ∧ 4 + n * 48 + 16 ≤ nbytes then
      let coeff := mergeFixed #[] ((Array.range (6 * n)).map (fun k => readF64BE p (off + 4 + k * 8))) 24 0
      let c0 := readF64BE p (off + 4 + 6 * n * 8)
      let c1 := readF64BE p (off + 4 + 6 * n * 8 + 8)
      let w : Warp := { list := listIndex, planeCount := n.toUInt32, coeff, center := #[c0, c1] }
      { acc with raw := { acc.raw with warps := acc.raw.warps.push w } }
    else acc
  else if id == 3 then
    if 56 ≤ nbytes then
      let k := (Array.range 5).map (fun j => readF64BE p (off + j * 8))
      let c0 := readF64BE p (off + 40)
      let c1 := readF64BE p (off + 48)
      let vg : Vignette := { list := listIndex, k, center := #[c0, c1] }
      { acc with raw := { acc.raw with vignettes := acc.raw.vignettes.push vg } }
    else acc
  else if id == 9 then
    if 76 ≤ nbytes then
      let u : Array UInt32 := (Array.range 10).map (fun j => decU32 true p (off + j * 4))
      let d : Array Float := (Array.range 4).map (fun j => readF64BE p (off + 40 + j * 8))
      let mapPlanes := (decU32 true p (off + 72)).toNat
      let numItems := u[8]!.toNat * u[9]!.toNat * mapPlanes
      if 0 < numItems ∧ numItems ≤ maxGainmapItems ∧ numItems * 4 ≤ nbytes - 76 then
        let pixels := p.extract (off + 76) (off + 76 + numItems * 4)
        let gm : Gainmap :=
          { list := listIndex, top := u[0]!, left := u[1]!, bottom := u[2]!,
            right := u[3]!, plane := u[4]!, planes := u[5]!, rowPitch := u[6]!,
            colPitch := u[7]!, mapPointsV := u[8]!, mapPointsH := u[9]!,
            mapPlanes := mapPlanes.toUInt32,
            mapSpacingV := d[0]!, mapSpacingH := d[1]!,
            mapOriginV := d[2]!, mapOriginH := d[3]!,
            pixels, pixelCount := numItems }
        { acc with raw := { acc.raw with gainmaps := acc.raw.gainmaps.push gm } }
      else acc
    else acc
  else acc

/-- Push one parsed opcode onto an image's opcode array. -/
def pushOpcode (acc : ImageInfo) (op : Opcode) : ImageInfo :=
  { acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push op } }

/-- One step of opcode parsing (recursive worker for `parseOpcodeList`). -/
def parseOpcodeListGo (p : ByteArray) (listIndex : UInt32) (numOpcodes : Nat)
    (i pos : Nat) (acc : ImageInfo) : ImageInfo :=
  if i ≥ numOpcodes then acc
  else if pos + 16 > p.size then acc
  else
    let off := pos + 16
    let nbytes := (decU32 true p (pos + 12)).toNat
    if nbytes > p.size || off + nbytes > p.size then acc
    else
      let op : Opcode :=
        { list := listIndex, id := decU32 true p pos,
          version := decU32 true p (pos + 4),
          flags := decU32 true p (pos + 8),
          params := p.extract off (off + nbytes) }
      let acc := pushOpcode acc op
      let acc := applyOpcodeExtra p listIndex op.id off nbytes acc
      parseOpcodeListGo p listIndex numOpcodes (i + 1) (off + nbytes) acc
termination_by numOpcodes - i
decreasing_by omega

/-- Parse a DNG opcode list (an `OpcodeList1/2/3` payload) into `img`, mirroring
`td_parse_opcode_list` in `tinydng_dng.c`.  This is a best-effort parser: a
malformed list aborts parsing at the failure point and returns the opcodes/
gainmaps/warps/vignettes accumulated so far, exactly as the C does. -/
def parseOpcodeList (listIndex : UInt32) (payload : ByteArray)
    (img : ImageInfo) : ImageInfo :=
  let p := payload
  if p.size < 4 then img
  else
    let numOpcodes := (decU32 true p 0).toNat
    if numOpcodes > maxOpcodes then img
    else parseOpcodeListGo p listIndex numOpcodes 0 4 img

/-- Apply a metadata tag.  Unknown tags are benign (the C parser ignores
them), which is what makes the reader forward compatible. -/
def applyDngTag (doc : Document) (_ifdIndex : UInt32) (img : ImageInfo)
    (e : Entry) : Except Error ImageInfo := do
  match e.tag with
  | 0x010F => return { img with exif := { img.exif with make := e.stringBytes doc } }
  | 0x0110 => return { img with exif := { img.exif with model := e.stringBytes doc } }
  | 0x0131 => return { img with exif := { img.exif with software := e.stringBytes doc } }
  | 0x0132 => return { img with exif := { img.exif with datetime := e.stringBytes doc } }
  | 0x010E => return { img with exif := { img.exif with imageDescription := e.stringBytes doc } }
  | 0x0112 =>
      match e.uintAt doc 0 with
      | some v => return { img with exif := { img.exif with orientation := v.toUInt16 } }
      | none => return img
  | 0x9201 =>
      match ratPair e doc with
      | some p => return { img with exif := { img.exif with shutterSpeed := some p } }
      | none => return img
  | 0x9202 =>
      match ratPair e doc with
      | some p => return { img with exif := { img.exif with apertureValue := some p } }
      | none => return img
  | 0x829A =>
      match ratPair e doc with
      | some p => return { img with exif := { img.exif with exposureTime := some p } }
      | none => return img
  | 0x8827 =>
      match e.uintAt doc 0 with
      | some v => return { img with exif := { img.exif with iso := some v.toUInt32 } }
      | none => return img
  | 0x828D =>
      let vals := (e.uints doc 2).getD #[]
      let dims := mergeFixed img.cfa.patternDim (vals.map (fun v => v.toUInt16)) 2 0
      let present := vals.size ≥ 2 || img.cfa.present
      let cfa := { img.cfa with patternDim := dims, present := present }
      return { img with cfa := cfa }
  | 0x828E =>
      let vals := (e.uints doc 16).getD #[]
      let pat := mergeFixed img.cfa.pattern (vals.map (fun v => v.toUInt8)) 16 0
      let cfa := { img.cfa with pattern := pat, patternSize := vals.size.toUInt8, present := vals.size > 0 || img.cfa.present }
      return { img with cfa := cfa }
  | 0xC616 =>
      let vals := (e.uints doc 4).getD #[]
      let pc := mergeFixed img.cfa.planeColor (vals.map (fun v => v.toUInt8)) 4 0
      let cfa := { img.cfa with planeColor := pc, planeColorCount := vals.size.toUInt8 }
      return { img with cfa := cfa }
  | 0xC617 =>
      match e.uintAt doc 0 with
      | some v =>
          let layout := if v == 1 then CfaLayout.bayer else if v == 2 then CfaLayout.xtrans else CfaLayout.unknown
          let cfa := { img.cfa with layout }
          return { img with cfa := cfa }
      | none => return img
  | 0xC61A =>
      let vals := (e.reals doc 4).getD #[]
      let bl := mergeFixed img.raw.blackLevel (vals.map (fun f => f.toInt32)) 4 0
      let raw := { img.raw with blackLevel := bl, blackLevelPresent := vals.size > 0 || img.raw.blackLevelPresent }
      return { img with raw := raw }
  | 0xC61B =>
      let vals := (e.reals doc 4).getD #[]
      let wl := mergeFixed img.raw.whiteLevel (vals.map (fun f => f.toInt32)) 4 0
      let raw := { img.raw with whiteLevel := wl, whiteLevelPresent := vals.size > 0 || img.raw.whiteLevelPresent }
      return { img with raw := raw }
  | 0xC61F =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with colorMatrix1 := pad vals 9 0, colorMatrixPresent := vals.size > 0 || img.raw.colorMatrixPresent }
      return { img with raw := raw }
  | 0xC620 =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with colorMatrix2 := pad vals 9 0 }
      return { img with raw := raw }
  | 0xC621 =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with cameraCalibration1 := pad vals 9 0, cameraCalibrationPresent := vals.size > 0 || img.raw.cameraCalibrationPresent }
      return { img with raw := raw }
  | 0xC622 =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with cameraCalibration2 := pad vals 9 0 }
      return { img with raw := raw }
  | 0xC667 =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with forwardMatrix1 := pad vals 9 0 }
      return { img with raw := raw }
  | 0xC668 =>
      let vals := (e.reals doc 9).getD #[]
      let raw := { img.raw with forwardMatrix2 := pad vals 9 0 }
      return { img with raw := raw }
  | 0xC625 =>
      let vals := (e.reals doc 3).getD #[]
      let raw := { img.raw with analogBalance := pad vals 3 0, hasAnalogBalance := vals.size > 0 || img.raw.hasAnalogBalance }
      return { img with raw := raw }
  | 0xC626 =>
      let vals := (e.reals doc 3).getD #[]
      let raw := { img.raw with asShotNeutral := pad vals 3 0, hasAsShotNeutral := vals.size > 0 || img.raw.hasAsShotNeutral }
      return { img with raw := raw }
  | 0xC635 =>
      match e.uintAt doc 0 with
      | some v => return { img with raw := { img.raw with calibrationIlluminant1 := v.toUInt16 } }
      | none => return img
  | 0xC636 =>
      match e.uintAt doc 0 with
      | some v => return { img with raw := { img.raw with calibrationIlluminant2 := v.toUInt16 } }
      | none => return img
  | 0xC612 =>
      let vals := (e.uints doc 4).getD #[]
      let dv := mergeFixed img.raw.dngVersion (vals.map (fun v => v.toUInt8)) 4 0
      return { img with raw := { img.raw with dngVersion := dv, hasDngVersion := vals.size ≥ 4 || img.raw.hasDngVersion } }
  | 0xC63B =>
      let vals := (e.uints doc 4).getD #[]
      let aa := mergeFixed img.raw.activeArea (vals.map (fun v => v.toUInt32)) 4 0
      return { img with raw := { img.raw with activeArea := aa, hasActiveArea := vals.size ≥ 4 || img.raw.hasActiveArea } }
  | 0xC679 =>
      match e.uintAt doc 0 with
      | some v => return { img with raw := { img.raw with defaultBlackRender := v.toUInt16, hasDefaultBlackRender := true } }
      | none => return img
  | 0xC660 =>
      match e.stringBytes doc with
      | some b => return { img with raw := { img.raw with profileName := some b } }
      | none => return img
  | 0xC664 =>
      let vals := (e.reals doc 64).getD #[]
      let tc := mergeFixed img.raw.profileToneCurve vals 64 0
      return { img with raw := { img.raw with profileToneCurve := tc, profileToneCurveCount := vals.size.toUInt16 } }
  | 0xC678 =>
      let vals := (e.reals doc 8).getD #[]
      let np := mergeFixed img.raw.noiseProfile vals 8 0
      return { img with raw := { img.raw with noiseProfile := np, noiseProfileCount := vals.size.toUInt16 } }
  | 0xC640 =>
      let vals := (e.uints doc 3).getD #[]
      let cr := mergeFixed img.raw.cr2Slices (vals.map (fun v => v.toUInt16)) 3 0
      return { img with raw := { img.raw with cr2Slices := cr, hasCr2Slices := vals.size ≥ 3 || img.raw.hasCr2Slices } }
  | 0xC6F3 =>
      match e.stringBytes doc with
      | some b => return { img with raw := { img.raw with semanticName := some b } }
      | none => return img
  | 0xC675 | 0xC676 | 0xC677 =>
      match e.payload doc with
      | some p => return parseOpcodeList e.tag.toUInt32 p img
      | none => return img
  | 0xC665 =>
      match e.uintAt doc 0 with
      | some v =>
          if v.toNat ≤ 2 then
            return { img with raw := { img.raw with profileEmbedPolicy := some (Int8.ofNat v.toNat) } }
          else return img
      | none => return img
  | 0xC618 =>
      let max := 1 <<< 20
      if e.count.toNat == 0 || e.count.toNat > max then return img
      else
        match e.uints doc max with
        | some vals =>
            return { img with raw := { img.raw with linearizationTable := vals.map (fun v => v.toUInt16) } }
        | none => return img
  | _ => return img

/-! ## Entry dispatch -/

def readU64Array (e : Entry) (doc : Document) (max : Nat) (ifdIndex : UInt32)
    : Except Error (Array UInt64) := do
  if e.count.toNat > max then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
            message := "array count exceeds cap" }
  if e.count.toNat == 0 then return #[]
  let n := e.count.toNat
  let some p := e.payload doc
    | throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
              offset := e.dataOff.toUInt64, message := "array range out of file bounds" }
  if p.size < n * e.typeSize then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
            offset := e.dataOff.toUInt64, message := "array range out of file bounds" }
  let some vals := e.uints doc max
    | throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
              offset := e.dataOff.toUInt64, message := "failed reading array element" }
  if vals.size != n then
    throw { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
            offset := e.dataOff.toUInt64, message := "failed reading array element" }
  return vals

/-- `td_read_scalar_uint`: element 0, ignored (`none`) above `UINT32_MAX`. -/
def Entry.scalarU32 (e : Entry) (doc : Document) : Option UInt64 :=
  match e.uintAt doc 0 with
  | some v => if v.toNat > 0xFFFFFFFF then none else some v
  | none => none

/-- `td_read_scalar_uint16`: element 0, ignored (`none`) above `UINT16_MAX`. -/
def Entry.scalarU16 (e : Entry) (doc : Document) : Option UInt64 :=
  match e.uintAt doc 0 with
  | some v => if v.toNat > 0xFFFF then none else some v
  | none => none

def applyEntry (doc : Document) (ifdIndex : UInt32) (st : ParsedIFD)
    (e : Entry) : Except Error ParsedIFD := do
  match e.tag with
  | 0x0100 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v => return { st with image := { st.image with width := v.toUInt32 }, hasWidth := true }
      | none => return st
  | 0x0101 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v => return { st with image := { st.image with height := v.toUInt32 }, hasHeight := true }
      | none => return st
  | 0x0102 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v =>
          if v.toNat > 0xFFFF then
            throw { status := .unsupported, stage := .ifd, ifd := ifdIndex,
                    tag := e.tag, message := "bits_per_sample exceeds 16-bit range" }
          else return { st with image := { st.image with bitsPerSample := v.toUInt16 }, hasBps := true }
      | none => return st
  | 0x0115 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU16 doc with
      | some v => return { st with image := { st.image with samplesPerPixel := v.toUInt16 }, hasSpp := true }
      | none => return st
  | 0x0103 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU16 doc with
      | some v => return { st with image := { st.image with compression := v.toUInt16 }, hasCompression := true }
      | none => return st
  | 0x011C =>
      if e.count.toNat == 0 then return st else
      match e.scalarU16 doc with
      | some v => return { st with image := { st.image with planarConfiguration := v.toUInt16 } }
      | none => return st
  | 0x013D =>
      if e.count.toNat == 0 then return st else
      match e.scalarU16 doc with
      | some v => return { st with image := { st.image with predictor := v.toUInt16 } }
      | none => return st
  | 0x0153 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU16 doc with
      | some v => return { st with image := { st.image with sampleFormat := v.toUInt16 } }
      | none => return st
  | 0x0116 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v => return { st with image := { st.image with rowsPerStrip := v.toUInt32 }, hasRows := true }
      | none => return st
  | 0x0142 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v => return { st with image := { st.image with tileWidth := v.toUInt32 }, hasTileWidth := true }
      | none => return st
  | 0x0143 =>
      if e.count.toNat == 0 then return st else
      match e.scalarU32 doc with
      | some v => return { st with image := { st.image with tileLength := v.toUInt32 }, hasTileLength := true }
      | none => return st
  | 0x0201 =>
      if e.count.toNat == 0 then return st else
      match e.uintAt doc 0 with
      | some v => return { st with jpegIfOffset := v }
      | none => return st
  | 0x0202 =>
      if e.count.toNat == 0 then return st else
      match e.uintAt doc 0 with
      | some v => return { st with jpegIfByteCount := v, image := { st.image with jpegByteCount := v } }
      | none => return st
  | 0x8769 =>
      match e.uintAt doc 0 with
      | some v => return { st with exifIfdOffset := some v.toNat }
      | none => return st
  | 0x0111 =>
      let vals ← readU64Array e doc (1 <<< 24) ifdIndex
      return { st with stripOffsets := vals }
  | 0x0117 =>
      let vals ← readU64Array e doc (1 <<< 24) ifdIndex
      return { st with stripByteCounts := vals }
  | 0x0144 =>
      let vals ← readU64Array e doc (1 <<< 24) ifdIndex
      return { st with tileOffsets := vals }
  | 0x0145 =>
      let vals ← readU64Array e doc (1 <<< 24) ifdIndex
      return { st with tileByteCounts := vals }
  | 0x014A =>
      let vals ← readU64Array e doc 4096 ifdIndex
      return { st with subIFDs := vals.map (fun v => v.toNat) }
  | _ =>
      let img ← applyDngTag doc ifdIndex st.image e
      return { st with image := img }

end Dng
