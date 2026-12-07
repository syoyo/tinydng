import Dng.Codec.ProgressiveJpeg
import Dng.Proofs.BaselineJpeg

namespace Dng

@[simp] theorem progressiveRefineBlock_size (coeffs : Array Int) (bits : Array Bool) :
    (progressiveRefineBlock coeffs bits).size = 64 := by
  simp [progressiveRefineBlock, List.length_range]

theorem progressiveRefineBlock_get (coeffs : Array Int) (bits : Array Bool)
    (i : Nat) (hi : i < 64) :
    (progressiveRefineBlock coeffs bits)[i]! =
      progressiveAcRefine (coeffs.getD i 0) (bits.getD i false) := by
  simp [progressiveRefineBlock, Array.getElem?_map, Array.getElem?_range, hi]

@[simp] theorem progressivePixels_size (coeffs : Array Int) (bits : Array Bool) :
    (progressivePixels coeffs bits).size = 64 := by
  simp [progressivePixels]

theorem progressivePixels_get (coeffs : Array Int) (bits : Array Bool)
    (i : Nat) (hi : i < 64) :
    (progressivePixels coeffs bits)[i]! =
      baselineIdctPixel (progressiveRefineBlock coeffs bits) (i % 8) (i / 8) := by
  simp [progressivePixels, baselineAcBlock, Array.getElem?_map, Array.getElem?_range, hi]

theorem progressivePixels_get_lt_256 (coeffs : Array Int) (bits : Array Bool)
    (i : Nat) (hi : i < 64) :
    ((progressivePixels coeffs bits)[i]!).toNat < 256 := by
  rw [progressivePixels_get coeffs bits i hi]
  exact clampU8_toNat_lt_256 _

end Dng
