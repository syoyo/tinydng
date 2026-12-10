import Dng.Basic
import Dng.Format
import Dng.Codec.PackBits
import Dng.Codec.Lzw
import Dng.Codec.Inflate
import Dng.Codec.Unpack
import Dng.Codec.Ljpeg

/-!
# Whole-image decode

`decodeImage` performs the same per-segment pipeline as
`tinydng_decode_image` for the lossless codecs (uncompressed, PackBits, LZW,
zlib/DEFLATE) and the TIFF predictors.  JPEG codecs are rejected here: their
pixel-exact models are outside this development's formal scope, while their
geometry and metadata are still validated by the differential harness.
-/

namespace Dng

def decodeFail (status : Status) (message : String) : Except Error α :=
  .error { status := status, stage := .decode, message := message }

def compressionName : UInt16 → String
  | 1 => "none"
  | 5 => "LZW"
  | 6 => "old JPEG"
  | 7 => "new JPEG"
  | 8 => "Deflate"
  | 32773 => "PackBits"
  | 34892 => "lossy JPEG"
  | n => s!"compression {n}"

def segmentInput (doc : Document) (seg : Segment) (need : Nat) :
    Except Error ByteArray := do
  let off := seg.offset.toNat
  if off > doc.data.size || need > doc.data.size - off then
    decodeFail .bounds "segment out of file bounds"
  else
    return doc.data.extract off (off + need)

def decodeBlockStored (doc : Document) (img : ImageInfo) (seg : Segment)
    (bw bh spp : Nat) : Except Error (Array UInt8) := do
  let bps := img.bitsPerSample.toNat
  let need :=
    if bps == 8 || bps == 16 || bps == 32 then
      bw * spp * (bps / 8) * bh
    else packedRowBytes bw spp bps * bh
  let src ←
    match img.compression with
    | 1 =>
      if seg.byteCount.toNat < need then
        decodeFail .bounds "strip/tile too small"
      else segmentInput doc seg need
    | 5 =>
      let raw ← segmentInput doc seg seg.byteCount.toNat
      match lzwDecode raw need with
      | some out => pure (ByteArray.mk out)
      | none => decodeFail .decode "LZW decode failed"
    | 32773 =>
      let raw ← segmentInput doc seg seg.byteCount.toNat
      match packbitsDecode raw need with
      | some out => pure (ByteArray.mk out)
      | none => decodeFail .decode "PackBits decode failed"
    | 8 =>
      let raw ← segmentInput doc seg seg.byteCount.toNat
      match inflateZlib raw need with
      | some out => pure (ByteArray.mk out)
      | none => decodeFail .decode "Deflate decode failed"
    | c => decodeFail .unsupported s!"unsupported compression: {compressionName c}"
  if src.size != need then
    decodeFail .decode "decompressed size mismatch"
  else
    let out := unpackBlock src bw bh spp bps doc.bigEndian false
    let bytes := outBytesFor bps
    if img.predictor == 2 then
      if img.sampleFormat == 3 then
        decodeFail .unsupported "predictor 2 invalid for float samples"
      else pure (unpredictH out bw bh spp bytes)
    else if img.predictor == 3 then
      if img.sampleFormat != 3 then
        decodeFail .unsupported "predictor 3 requires float samples"
      else pure (unpredictFP out bw bh spp bytes)
    else pure out

/-- Copy `ob` bytes from `block[srcOff..]` into `out` at `dstOff`. -/
def copyBlockBytes (out block : Array UInt8) (dstOff srcOff ob : Nat) : Array UInt8 :=
  (List.range ob).foldl
    (fun out b => out.set! (dstOff + b) block[srcOff + b]!) out

/-- Scatter one decoded block with an explicit plane selector. -/
def scatterBlockWith (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat) : Array UInt8 :=
  (List.range bh).foldl (fun out dy =>
    (List.range bw).foldl (fun out dx =>
      let x := seg.x.toNat + dx
      let y := seg.y.toNat + dy
      if x < w && y < h then
        (List.range effSpp).foldl (fun out c =>
          let srcOff := ((dy * bw + dx) * effSpp + c) * ob
          if srcOff + ob <= block.size then
            let dstSample := (y * w + x) * spp + planeSel c
            let dstOff := dstSample * ob
            copyBlockBytes out block dstOff srcOff ob
          else out) out
      else out) out) out

/-- Scatter one decoded block into the output image. -/
def scatterBlock (out block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat) (planar : Bool) : Array UInt8 :=
  if planar then
    scatterBlockWith (fun _ => seg.plane.toNat) out block seg bw bh spp effSpp ob w h
  else
    scatterBlockWith (fun c => c) out block seg bw bh spp effSpp ob w h

def foldlMError {α β : Type} (f : β → α → Except Error β) : List α → β → Except Error β
  | [], b => .ok b
  | x :: xs, b => f b x >>= fun b' => foldlMError f xs b'

def decodeBlock (doc : Document) (img : ImageInfo) (seg : Segment)
    (bw bh effSpp : Nat) : Except Error (Array UInt8) := do
  let blk ←
    -- C routes both OLD_JPEG (6) and NEW_JPEG (7) above 8 bits to LJPEG.
    if (img.compression == 6 || img.compression == 7) && img.bitsPerSample.toNat > 8 then
      -- `ljpegDecodeBytes` dispatches multi-component (interleaved) frames
      -- to the verified `ljpegDecodeMulti` scan.
      let raw ← segmentInput doc seg seg.byteCount.toNat
      match ljpegDecodeBytes raw bw bh effSpp with
      | some lj => pure lj
      | none => decodeFail .decode "lossless JPEG decode failed"
    else
      decodeBlockStored doc img seg bw bh effSpp
  if blk.size != bw * bh * effSpp * outBytesFor img.bitsPerSample.toNat then
    decodeFail .internal "decoded block size mismatch"
  else
    pure blk

def decodeSegment (doc : Document) (img : ImageInfo) (out : Array UInt8)
    (seg : Segment) : Except Error (Array UInt8) := do
  let w := img.width.toNat
  let h := img.height.toNat
  let spp := img.samplesPerPixel.toNat
  let bps := img.bitsPerSample.toNat
  let ob := outBytesFor bps
  let planar := img.planarConfiguration == 2 && spp > 1
  let effSpp := if planar then 1 else spp
  let bw := seg.w.toNat
  let bh := seg.h.toNat
  if bw == 0 || bh == 0 then
    pure out
  else
    if seg.plane.toNat >= spp then
      decodeFail .bounds "segment plane out of range"
    else
      let block ← decodeBlock doc img seg bw bh effSpp
      pure (scatterBlock out block seg bw bh spp effSpp ob w h planar)

/-- Unsupported `BitsPerSample`: zero, 17..31, > 32, or above 16 on a JPEG
strip (JPEG precision is at most 16 bits; C: `td_geom_init`). -/
def bpsBad (img : ImageInfo) : Bool :=
  let bps := img.bitsPerSample.toNat
  bps == 0 || (bps > 16 && bps != 32) ||
    ((img.compression == 6 || img.compression == 7) && bps > 16)

/-- Default C decode-memory cap (`TINYDNG_DEFAULT_MEMORY_CAP_BYTES`). -/
def decodeMemoryCap : Nat := 512 * 1024 * 1024

/-- Images the decoder refuses up front: more than 2^30 pixels, or an output
buffer above the default memory cap (C fails that allocation with a
memory-cap error; found by dngfuzz, where the model otherwise tried to
allocate the multi-GB buffer).  Scratch buffers are not modelled, so an
output just under the cap can still differ from C. -/
def imageTooBig (img : ImageInfo) : Bool :=
  let w := img.width.toNat
  let h := img.height.toNat
  w * h > (1 <<< 30) ||
    w * h * img.samplesPerPixel.toNat * outBytesFor img.bitsPerSample.toNat > decodeMemoryCap

def decodeImage (doc : Document) (img : ImageInfo) : Except Error (Array UInt8) := do
  let w := img.width.toNat
  let h := img.height.toNat
  let spp := img.samplesPerPixel.toNat
  let bps := img.bitsPerSample.toNat
  if w == 0 || h == 0 || spp == 0 || spp > 16 then
    decodeFail .parse "invalid decode geometry"
  if img.planarConfiguration != 1 && img.planarConfiguration != 2 then
    decodeFail .parse "invalid planar configuration"
  if bpsBad img then
    decodeFail .unsupported "unsupported bits per sample"
  if imageTooBig img then
    decodeFail .bounds "image too large"
  let ob := outBytesFor bps
  let out : Array UInt8 := Array.replicate (w * h * spp * ob) 0
  foldlMError (decodeSegment doc img) img.segments.toList out

end Dng