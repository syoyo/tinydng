import Dng.Codec.BaselineJpeg

/-!
# DC-only baseline-JPEG pixel proofs
-/

namespace Dng

@[simp] theorem baselineDcBlock_size (dc q : Int) :
    (baselineDcBlock dc q).size = 64 := by
  simp [baselineDcBlock]

theorem baselineDcBlock_get (dc q : Int) (i : Nat) (hi : i < 64) :
    (baselineDcBlock dc q)[i]! = baselineDcPixel dc q := by
  simp [baselineDcBlock, Array.getElem?_replicate, hi]

/-- Every pixel of a DC-only block is in the valid 8-bit range. -/
theorem baselineDcPixel_lt_256 (dc q : Int) :
    (baselineDcPixel dc q).toNat < 256 := by
  unfold baselineDcPixel clampU8
  exact Nat.mod_lt _ (by decide)

theorem clampU8_toNat_lt_256 (v : Int) : (clampU8 v).toNat < 256 := by
  unfold clampU8
  exact Nat.mod_lt _ (by decide)

@[simp] theorem baselineAcBlock_size (coeffs : Array Int) :
    (baselineAcBlock coeffs).size = 64 := by
  simp [baselineAcBlock, List.length_range]

theorem baselineAcBlock_get (coeffs : Array Int) (i : Nat) (hi : i < 64) :
    (baselineAcBlock coeffs)[i]! = baselineIdctPixel coeffs (i % 8) (i / 8) := by
  simp [baselineAcBlock, Array.getElem?_map, Array.getElem?_range, hi]

theorem baselineAcBlock_get_lt_256 (coeffs : Array Int) (i : Nat) (hi : i < 64) :
    ((baselineAcBlock coeffs)[i]!).toNat < 256 := by
  rw [baselineAcBlock_get coeffs i hi]
  exact clampU8_toNat_lt_256 _


theorem baselineDcPixelFromEntropy_lt_256 (tbl : HCode) (ent : ByteArray)
    (pos : Nat) (q : Int) {px : UInt8} {pos' : Nat}
    (h : baselineDcPixelFromEntropy tbl ent pos q = some (px, pos')) :
    px.toNat < 256 := by
  unfold baselineDcPixelFromEntropy at h
  cases hdc : baselineDcCoeffFromEntropy tbl ent pos with
  | none => simp [hdc] at h
  | some dp =>
    rcases dp with ⟨dc, p⟩
    simp only [hdc] at h
    cases h
    exact clampU8_toNat_lt_256 _


@[simp] theorem baselineDequantBlock_size (coeffs q : Array Int) :
    (baselineDequantBlock coeffs q).size = 64 := by
  simp [baselineDequantBlock, List.length_range]

theorem baselineBlockFromEntropy_size (tblDc tblAc : HCode) (ent : ByteArray)
    (pos fuel : Nat) (q : Array Int) {px : Array UInt8} {p : Nat}
    (h : baselineBlockFromEntropy tblDc tblAc ent pos fuel q = some (px, p)) :
    px.size = 64 := by
  unfold baselineBlockFromEntropy at h
  cases hb : baselineDecodeBlock tblDc tblAc ent pos fuel with
  | none => simp [hb] at h
  | some bp =>
    rcases bp with ⟨coeffs, p0⟩
    simp only [hb] at h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [baselineAcBlock_size]

theorem baselineBlockFromEntropy_get_lt_256 (tblDc tblAc : HCode) (ent : ByteArray)
    (pos fuel : Nat) (q : Array Int) {px : Array UInt8} {p : Nat}
    (h : baselineBlockFromEntropy tblDc tblAc ent pos fuel q = some (px, p))
    (i : Nat) (hi : i < 64) :
    (px[i]!).toNat < 256 := by
  unfold baselineBlockFromEntropy at h
  cases hb : baselineDecodeBlock tblDc tblAc ent pos fuel with
  | none => simp [hb] at h
  | some bp =>
    rcases bp with ⟨coeffs, p0⟩
    simp only [hb] at h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact baselineAcBlock_get_lt_256 _ i hi


end Dng
