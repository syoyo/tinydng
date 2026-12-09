import Dng.Tiff

/-!
# Segment table construction

This is the executable counterpart of `td_build_segments` in
`tinydng_tiff.c`: geometry validation, tiled/striped/JPEG-interchange
segment enumeration, and the checked `off + byte_count ≤ size` test for every
segment.
-/

namespace Dng

def ceilDivU64 (a b : Nat) : Nat := a / b + (if a % b == 0 then 0 else 1)

def pushSegmentChecked (doc : Document) (ifdIndex : UInt32) (tag : UInt16)
    (segs : Array Segment) (seg : Segment) : Except Error (Array Segment) :=
  if seg.offset.toNat > doc.data.size ||
      seg.byteCount.toNat > doc.data.size - seg.offset.toNat then
    throw { status := .bounds, stage := .geometry, ifd := ifdIndex, tag := tag,
            offset := seg.offset, message := "segment out of range" }
  else pure (segs.push seg)

def tileSegment (st : ParsedIFD) (img : ImageInfo)
    (w h tw tl across perPlane i : Nat) : Segment :=
  let loc := if perPlane > 0 then i % perPlane else 0
  let col := if across > 0 then loc % across else 0
  let row := if across > 0 then loc / across else 0
  let x := col * tw
  let y := row * tl
  let off := st.tileOffsets[i]!
  let bc := st.tileByteCounts[i]!
  -- Tiles are always decoded at full TileWidth x TileLength (TIFF 6.0: edge
  -- tiles are padded), as C's `td_block_dims` does; the scatter crops the
  -- padding against the image bounds.  Cropping here made every codec read
  -- edge tiles with the wrong row stride (found by the LJPEG tiled corpus).
  let _ := (w, h)
  let sw := tw
  let sh := tl
  let plane := if perPlane > 0 then i / perPlane else 0
  { offset := off, byteCount := bc, index := i.toUInt32,
    x := x.toUInt32, y := y.toUInt32, w := sw.toUInt32, h := sh.toUInt32,
    plane := plane.toUInt16, kind := .tile }

def buildTileSegments (doc : Document) (ifdIndex : UInt32) (st : ParsedIFD)
    (img : ImageInfo) (w h spp : Nat) (planar : UInt16) :
    Except Error (Array Segment) := do
  let tw := img.tileWidth.toNat
  let tl := img.tileLength.toNat
  let across := ceilDivU64 w tw
  let down := ceilDivU64 h tl
  let perPlane := across * down
  forIn (List.range st.tileOffsets.size) #[] (fun i segs => do
    let segs ← pushSegmentChecked doc ifdIndex 0x0144 segs
      (tileSegment st img w h tw tl across perPlane i)
    pure (ForInStep.yield segs))

def stripSegment (st : ParsedIFD) (img : ImageInfo) (h rows stripsPerPlane i : Nat) :
    Segment :=
  let loc := if stripsPerPlane > 0 then i % stripsPerPlane else 0
  let plane := if stripsPerPlane > 0 then i / stripsPerPlane else 0
  let y := loc * rows
  let off := st.stripOffsets[i]!
  let bc := st.stripByteCounts[i]!
  let sh := if y >= h then 0 else if h - y < rows then h - y else rows
  { offset := off, byteCount := bc, index := i.toUInt32,
    x := 0, y := y.toUInt32, w := img.width, h := sh.toUInt32,
    plane := plane.toUInt16, kind := .strip }

def buildStripSegments (doc : Document) (ifdIndex : UInt32) (st : ParsedIFD)
    (img : ImageInfo) (h rows spp : Nat) (planar : UInt16) :
    Except Error (Array Segment) := do
  let stripsPerPlane := ceilDivU64 h rows
  forIn (List.range st.stripOffsets.size) #[] (fun i segs => do
    let segs ← pushSegmentChecked doc ifdIndex 0x0111 segs
      (stripSegment st img h rows stripsPerPlane i)
    pure (ForInStep.yield segs))

def buildSegmentsDispatch (doc : Document) (ifdIndex : UInt32) (st : ParsedIFD)
    (img : ImageInfo) (w h spp : Nat) (planar : UInt16) :
    Except Error (Array Segment) := do
  let tiled := st.hasTileWidth && st.hasTileLength && img.tileWidth > 0 &&
    img.tileLength > 0 && st.tileOffsets.size > 0
  if tiled then
    let tw := img.tileWidth.toNat
    let tl := img.tileLength.toNat
    let across := ceilDivU64 w tw
    let down := ceilDivU64 h tl
    let perPlane := across * down
    let expected := perPlane * (if planar == 2 then spp else 1)
    if st.tileOffsets.size != st.tileByteCounts.size ||
        st.tileOffsets.size != expected then
      throw { status := .parse, stage := .geometry, ifd := ifdIndex,
              tag := 0x0144, message := "tile count mismatch" }
    else
      buildTileSegments doc ifdIndex st img w h spp planar
  else
    let rows := if st.hasRows && img.rowsPerStrip != 0 then img.rowsPerStrip.toNat else h
    if st.stripOffsets.size == 0 && st.jpegIfOffset != 0 then
      let off := st.jpegIfOffset.toNat
      let bc0 := st.jpegIfByteCount.toNat
      if off > doc.data.size then
        throw { status := .bounds, stage := .geometry, ifd := ifdIndex,
                tag := 0x0201, offset := st.jpegIfOffset,
                message := "jpeg interchange out of range" }
      else
        let bc := if bc0 == 0 || bc0 > doc.data.size - off then doc.data.size - off else bc0
        if bc == 0 then
          throw { status := .bounds, stage := .geometry, ifd := ifdIndex,
                  tag := 0x0201, offset := st.jpegIfOffset,
                  message := "jpeg interchange out of range" }
        else
          let segs : Array Segment := #[]
          pushSegmentChecked doc ifdIndex 0x0201 segs
            { offset := st.jpegIfOffset, byteCount := bc.toUInt64,
              index := 0, x := 0, y := 0, w := img.width, h := img.height,
              plane := 0, kind := .strip }
    else
      let stripsPerPlane := ceilDivU64 h rows
      let expected := stripsPerPlane * (if planar == 2 then spp else 1)
      if st.stripOffsets.size != st.stripByteCounts.size ||
          st.stripOffsets.size == 0 || st.stripOffsets.size != expected then
        throw { status := .parse, stage := .geometry, ifd := ifdIndex,
                tag := 0x0111, message := "strip count mismatch" }
      else
        buildStripSegments doc ifdIndex st img h rows spp planar


def buildSegments (doc : Document) (ifdIndex : UInt32) (st : ParsedIFD)
    : Except Error (Array Segment) := do
  let img := st.image
  if !st.hasWidth || !st.hasHeight || img.width == 0 || img.height == 0 then
    throw { status := .parse, stage := .geometry, ifd := ifdIndex,
            tag := 0x0100, message := "missing or zero image dimensions" }
  if img.samplesPerPixel == 0 || img.samplesPerPixel > 16 then
    throw { status := .unsupported, stage := .geometry, ifd := ifdIndex,
            tag := 0x0115, message := "unsupported samples_per_pixel" }
  if img.planarConfiguration != 1 && img.planarConfiguration != 2 then
    throw { status := .unsupported, stage := .geometry, ifd := ifdIndex,
            tag := 0x011C, message := "unsupported planar_configuration" }
  let w := img.width.toNat
  let h := img.height.toNat
  if w * h > (1 <<< 30) then
    throw { status := .bounds, stage := .geometry, ifd := ifdIndex,
            message := "image too large" }
  let planar := img.planarConfiguration
  let spp := img.samplesPerPixel.toNat
  let tiled := st.hasTileWidth && st.hasTileLength && img.tileWidth > 0 &&
    img.tileLength > 0 && st.tileOffsets.size > 0
  buildSegmentsDispatch doc ifdIndex st img w h spp planar
end Dng
