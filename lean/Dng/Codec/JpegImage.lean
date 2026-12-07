import Dng.Codec.BaselineJpeg
import Dng.Codec.ProgressiveJpeg

/-!
# Image-level baseline/progressive JPEG assembly

Block decoders are composed into a raster by concatenating their 8x8 pixel
blocks.  Size/bound proofs live in `Dng/Proofs/JpegImage.lean`.
-/

namespace Dng

/-- Baseline image: dequantise + IDCT each coefficient block, then concatenate. -/
def baselineImage (blocks : Array (Array Int)) (q : Array Int) : Array UInt8 :=
  blocks.toList.foldl
    (fun out c => out ++ baselineAcBlock (baselineDequantBlock c q)) #[]

/-- Progressive image: refine each block's coefficients, IDCT, then concatenate. -/
def progressiveImage (blocks : Array (Array Int)) (bits : Array (Array Bool)) :
    Array UInt8 :=
  (List.range blocks.size).foldl (fun out i =>
    out ++ progressivePixels (blocks.getD i #[]) (bits.getD i #[])) #[]


/-- Baseline MCU/block-grid image as a flat block/pixel loop. -/
def baselineGridImage (bw bh : Nat) (blocks : Array (Array Int)) (q : Array Int) :
    Array UInt8 :=
  (List.range (bw * bh * 64)).foldl (fun out k =>
    let row := k / (bw * 64)
    let bx := (k / 64) % bw
    let i := k % 64
    let c := blocks.getD (row * bw + bx) #[]
    let blk := baselineAcBlock (baselineDequantBlock c q)
    out.set! ((row * 8 + i / 8) * (bw * 8) + (bx * 8 + i % 8)) (blk.getD i 0))
    (Array.replicate (bw * 8 * bh * 8) 0)

/-- Progressive MCU/block-grid image as a flat block/pixel loop. -/
def progressiveGridImage (bw bh : Nat) (blocks : Array (Array Int))
    (bits : Array (Array Bool)) : Array UInt8 :=
  (List.range (bw * bh * 64)).foldl (fun out k =>
    let row := k / (bw * 64)
    let bx := (k / 64) % bw
    let i := k % 64
    let c := blocks.getD (row * bw + bx) #[]
    let b := bits.getD (row * bw + bx) #[]
    let blk := progressivePixels c b
    out.set! ((row * 8 + i / 8) * (bw * 8) + (bx * 8 + i % 8)) (blk.getD i 0))
    (Array.replicate (bw * 8 * bh * 8) 0)


end Dng
