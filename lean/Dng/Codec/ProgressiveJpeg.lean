import Dng.Codec.BaselineJpeg

/-!
# Progressive-JPEG coefficient refinement (pixel-level subset)

Progressive JPEG transmits coefficients in scans and refines them with
successive-approximation bits.  This module models the AC refinement step
(each refinement bit adds one in the coefficient's sign direction) and
reconstructs pixels through the verified DC+AC IDCT block model.
-/

namespace Dng

/-- One AC successive-approximation refinement step.  A set refinement bit
moves the coefficient one unit in its sign direction. -/
def progressiveAcRefine (c : Int) (bit : Bool) : Int :=
  if bit then (if c < 0 then c - 1 else c + 1) else c

/-- Refine a 64-coefficient block from one progressive scan's bits. -/
def progressiveRefineBlock (coeffs : Array Int) (bits : Array Bool) : Array Int :=
  (List.range 64).toArray.map
    (fun i => progressiveAcRefine (coeffs.getD i 0) (bits.getD i false))

/-- Progressive pixel reconstruction: refine coefficients, then run the
verified DC+AC IDCT/level-shift/clamp path. -/
def progressivePixels (coeffs : Array Int) (bits : Array Bool) : Array UInt8 :=
  baselineAcBlock (progressiveRefineBlock coeffs bits)

end Dng
