import Dng.Codec.Ljpeg
import Dng.Codec.Unpack

namespace Dng

theorem segment_range {off byteCount size : Nat}
    (h : off ≤ size) (h2 : byteCount ≤ size - off) :
    off + byteCount ≤ size := by
  omega

theorem entry_row_in_bounds {entriesStart n stride ptrSize size i : Nat}
    (hfit : entriesStart + n * stride + ptrSize ≤ size) (hi : i < n) :
    entriesStart + i * stride + stride ≤ size := by
  have hi1 : i + 1 ≤ n := by omega
  have hmul : (i + 1) * stride ≤ n * stride := Nat.mul_le_mul_right stride hi1
  have heq : (i + 1) * stride = i * stride + stride := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem writeLE16_size (a : Array UInt8) (off : Nat) (v : Nat) :
    (writeLE16 a off v).size = a.size := by
  simp [writeLE16]

theorem writeLE32_size (a : Array UInt8) (off : Nat) (v : Nat) :
    (writeLE32 a off v).size = a.size := by
  simp [writeLE32]

theorem readLE16_lt (a : Array UInt8) (off : Nat) : readLE16 a off < 65536 := by
  unfold readLE16
  show _ < 2 ^ 16
  apply Nat.or_lt_two_pow (n := 16)
  · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide)
  · rw [Nat.shiftLeft_eq]
    have h : a[off + 1]!.toNat < 256 := UInt8.toNat_lt _
    omega

theorem readLE32_lt (a : Array UInt8) (off : Nat) : readLE32 a off < 4294967296 := by
  unfold readLE32
  show _ < 2 ^ 32
  apply Nat.or_lt_two_pow (n := 32)
  · apply Nat.or_lt_two_pow (n := 32)
    · apply Nat.or_lt_two_pow (n := 32)
      · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide)
      · rw [Nat.shiftLeft_eq]
        have h : a[off + 1]!.toNat < 256 := UInt8.toNat_lt _
        omega
    · rw [Nat.shiftLeft_eq]
      have h : a[off + 2]!.toNat < 256 := UInt8.toNat_lt _
      omega
  · rw [Nat.shiftLeft_eq]
    have h : a[off + 3]!.toNat < 256 := UInt8.toNat_lt _
    omega

theorem extendSign_bounds {v s : Nat} (hs : 0 < s) (hv : v < 2 ^ s) :
    -(((2 ^ s) - 1 : Nat) : Int) ≤ extendSign v s ∧
    extendSign v s ≤ (((2 ^ s) - 1 : Nat) : Int) := by
  unfold extendSign
  have hsne : (s == 0) = false := by
    simp [Nat.pos_iff_ne_zero.mp hs]
  simp [hsne]
  split
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
    have hvle : v ≤ 2 ^ s - 1 := by omega
    constructor <;> omega
  · constructor
    · omega
    · have hle : v ≤ 2 ^ s - 1 := by omega
      exact_mod_cast hle

end Dng