import Dng.Basic
import Dng.Codec.Ljpeg

/-!
# Baseline-JPEG DC-only block model

A deliberately small, pixel-level baseline-JPEG reconstruction subset: an
8x8 block whose AC coefficients are all zero.  The inverse DCT of a DC-only
coefficient is a constant block with value `DC / 8 + 128` (JPEG level shift),
clamped to `[0, 255]`.  This module models that reconstruction and is the
pixel-level counterpart to the marker-level baseline rejection rules.
-/

namespace Dng

def clampU8 (v : Int) : UInt8 :=
  UInt8.ofNat (Int.toNat (min 255 (max 0 v)))

/-- DC-only inverse-DCT pixel value: `clamp(DC * Q / 8 + 128)`. -/
def baselineDcPixel (dc q : Int) : UInt8 :=
  clampU8 (dc * q / 8 + 128)

/-- A DC-only baseline-JPEG 8x8 block, in raster order. -/
def baselineDcBlock (dc q : Int) : Array UInt8 :=
  Array.replicate 64 (baselineDcPixel dc q)

/-- Fixed-point 8x8 cosine basis (`64 * cos((2x+1)u*pi/16)`), row-major by
frequency index `u*8+x`. -/
def cosTable : Array Int :=
  #[64, 64, 64, 64, 64, 64, 64, 64, 63, 53, 36, 12, -12, -36, -53, -63, 59, 24, -24, -59, -59, -24, 24, 59, 53, -12, -63, -36, 36, 63, 12, -53, 45, -45, -45, 45, 45, -45, -45, 45, 36, -63, 12, 53, -53, -12, 63, -36, 24, -59, 59, -24, -24, 59, -59, 24, 12, -36, 53, -63, 63, -53, 36, -12]

/-- Integer approximation of the 2-D inverse DCT for one 8x8 block.  A
single DC coefficient contributes `F00 / 8`, matching the JPEG level-shift
convention used by `baselineDcPixel`. -/
def baselineIdct2 (coeffs : Array Int) (x y : Nat) : Int :=
  (List.range 8).foldl (fun acc v =>
    (List.range 8).foldl (fun acc u =>
      acc + coeffs.getD (v * 8 + u) 0 *
        cosTable.getD (u * 8 + x) 0 * cosTable.getD (v * 8 + y) 0) acc) 0

def baselineIdctPixel (coeffs : Array Int) (x y : Nat) : UInt8 :=
  clampU8 (baselineIdct2 coeffs x y / 32768 + 128)

/-- Full 8x8 baseline block reconstruction from 64 quantised DCT
coefficients (DC + AC), mapped back in raster order. -/
def baselineAcBlock (coeffs : Array Int) : Array UInt8 :=
  (List.range 64).toArray.map (fun i => baselineIdctPixel coeffs (i % 8) (i / 8))


/-- Baseline-JPEG DC Huffman + amplitude decode.  The canonical Huffman
reader and sign-extension rule are shared with the lossless-JPEG model. -/
def baselineDcCoeffFromEntropy (tbl : HCode) (ent : ByteArray) (pos : Nat) :
    Option (Int × Nat) := do
  let (cat, p1) ← jHuff tbl ent pos
  if cat == 0 then pure (0, p1)
  else
    let (v, p2) ← jReadBits ent p1 cat
    pure (extendSign v cat, p2)

/-- Baseline-JPEG DC coefficient -> dequant -> IDCT/level-shift/clamp pixel,
the DC subset of the full Huffman + dequant + IDCT path. -/
def baselineDcPixelFromEntropy (tbl : HCode) (ent : ByteArray) (pos : Nat) (q : Int) :
    Option (UInt8 × Nat) := do
  let (dc, p) ← baselineDcCoeffFromEntropy tbl ent pos
  pure (baselineDcPixel dc q, p)


/-- JPEG zig-zag scan order. -/
def jpegZigzag : Array Nat :=
  #[0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5,
    12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
    35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51,
    58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63]

/-- Baseline AC Huffman loop: run/size symbols, EOB, and ZRL. -/
def baselineDecodeAc (tbl : HCode) (ent : ByteArray) :
    Nat → Nat → Array Int → Nat → Option (Array Int × Nat)
  | 0, _, _, _ => none
  | fuel + 1, k, coeffs, pos =>
    if k >= 64 then some (coeffs, pos)
    else
      match jHuff tbl ent pos with
      | none => none
      | some (rs, p1) =>
        let run := rs >>> 4
        let size := rs &&& 15
        if size == 0 then
          if run == 0 then some (coeffs, p1)
          else if run == 15 then
            baselineDecodeAc tbl ent fuel (k + 16) coeffs p1
          else none
        else
          let k := k + run
          if k >= 64 then some (coeffs, p1)
          else
            match jReadBits ent p1 size with
            | none => none
            | some (v, p2) =>
              baselineDecodeAc tbl ent fuel (k + 1)
                (coeffs.set! (jpegZigzag[k]!) (extendSign v size)) p2

/-- Baseline DCT block: DC Huffman/amplitude, then the AC loop. -/
def baselineDecodeBlock (tblDc tblAc : HCode) (ent : ByteArray) (pos fuel : Nat) :
    Option (Array Int × Nat) := do
  let (cat, p1) ← jHuff tblDc ent pos
  let (dc, p2) ←
    if cat == 0 then pure (0, p1)
    else do
      let (v, p2) ← jReadBits ent p1 cat
      pure (extendSign v cat, p2)
  baselineDecodeAc tblAc ent fuel 1 ((Array.replicate 64 0).set! 0 dc) p2

/-- Dequantise a 64-coefficient block. -/
def baselineDequantBlock (coeffs q : Array Int) : Array Int :=
  (List.range 64).toArray.map (fun i => coeffs.getD i 0 * q.getD i 0)

/-- Full baseline entropy-to-pixel block path: Huffman DC/AC, dequant, IDCT,
level shift, clamp. -/
def baselineBlockFromEntropy (tblDc tblAc : HCode) (ent : ByteArray)
    (pos fuel : Nat) (q : Array Int) : Option (Array UInt8 × Nat) := do
  let (coeffs, p) ← baselineDecodeBlock tblDc tblAc ent pos fuel
  pure (baselineAcBlock (baselineDequantBlock coeffs q), p)


end Dng
