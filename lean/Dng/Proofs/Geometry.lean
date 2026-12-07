import Dng.Geometry
import Dng.Codec.Unpack

namespace Dng

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have hdiv0 := Nat.div_add_mod a b
  have hdiv : a / b * b + a % b = a := by
    rw [Nat.mul_comm]
    exact hdiv0
  have hmod := Nat.mod_lt a hb
  unfold ceilDiv
  by_cases hz : a % b = 0
  · have hbne : (a % b == 0) = true := by simp [hz]
    simp [hbne]
    omega
  · have hbne : (a % b == 0) = false := by simp [hz]
    simp [hbne]
    calc
      a = a / b * b + a % b := hdiv.symm
      _ ≤ a / b * b + b := by omega
      _ = (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul]

theorem packedRowBytes_ge (w spp bps : Nat) :
    w * spp * bps ≤ packedRowBytes w spp bps * 8 := by
  simpa [packedRowBytes, Nat.mul_assoc] using
    ceilDiv_mul_ge (a := w * spp * bps) (b := 8) (by decide)

theorem outBytesFor_pos (bps : Nat) : 0 < outBytesFor bps := by
  unfold outBytesFor
  split
  · decide
  · split
    · decide
    · decide

theorem outBytesFor_eq_one {bps : Nat} (h : bps ≤ 8) : outBytesFor bps = 1 := by
  unfold outBytesFor
  simp [h]

theorem outBytesFor_eq_two {bps : Nat} (h8 : ¬ bps ≤ 8) (h16 : bps ≤ 16) :
    outBytesFor bps = 2 := by
  have h8' : 8 < bps := by omega
  unfold outBytesFor
  simp [h8', h16]

theorem outBytesFor_eq_four {bps : Nat} (h16 : ¬ bps ≤ 16) :
    outBytesFor bps = 4 := by
  have h8 : ¬ bps ≤ 8 := by omega
  unfold outBytesFor
  simp [h8, h16]

theorem storedBytesFor_pos {bps : Nat} (h : 0 < bps) : 0 < storedBytesFor bps := by
  have hle := ceilDiv_mul_ge (a := bps) (b := 8) (by decide)
  have hceil : 0 < ceilDiv bps 8 := by
    apply Nat.pos_of_ne_zero
    intro hzero
    simp [hzero] at hle
    omega
  unfold storedBytesFor
  split
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (h8 | h16) | h32
    · subst h8; decide
    · subst h16; decide
    · subst h32; decide
  · exact hceil



end Dng