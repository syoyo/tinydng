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




/-- `writeLE16` writes exactly the low/high little-endian bytes. -/
theorem writeLE16_get (a : Array UInt8) (off v : Nat) (h : off + 1 < a.size) :
    (writeLE16 a off v)[off]! = UInt8.ofNat (v &&& 255) ∧
    (writeLE16 a off v)[off + 1]! = UInt8.ofNat ((v >>> 8) &&& 255) := by
  constructor
  · unfold writeLE16
    rw [Array.getElem!_set!_ne _ (off + 1) off _ (by omega)]
    exact Array.getElem!_set!_self _ off _ (by omega)
  · unfold writeLE16
    exact Array.getElem!_set!_self _ (off + 1) _ (by simpa [Array.size_set!] using h)

/-- `writeLE32` writes exactly the four little-endian bytes. -/
theorem writeLE32_get (a : Array UInt8) (off v : Nat) (h : off + 3 < a.size) :
    (writeLE32 a off v)[off]! = UInt8.ofNat (v &&& 255) ∧
    (writeLE32 a off v)[off + 1]! = UInt8.ofNat ((v >>> 8) &&& 255) ∧
    (writeLE32 a off v)[off + 2]! = UInt8.ofNat ((v >>> 16) &&& 255) ∧
    (writeLE32 a off v)[off + 3]! = UInt8.ofNat ((v >>> 24) &&& 255) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold writeLE32
    rw [Array.getElem!_set!_ne _ (off + 3) off _ (by omega)]
    rw [Array.getElem!_set!_ne _ (off + 2) off _ (by omega)]
    rw [Array.getElem!_set!_ne _ (off + 1) off _ (by omega)]
    exact Array.getElem!_set!_self _ off _ (by omega)
  · unfold writeLE32
    rw [Array.getElem!_set!_ne _ (off + 3) (off + 1) _ (by omega)]
    rw [Array.getElem!_set!_ne _ (off + 2) (off + 1) _ (by omega)]
    exact Array.getElem!_set!_self _ (off + 1) _ (by rw [Array.size_set!]; omega)
  · unfold writeLE32
    rw [Array.getElem!_set!_ne _ (off + 3) (off + 2) _ (by omega)]
    exact Array.getElem!_set!_self _ (off + 2) _ (by
      rw [Array.size_set!, Array.size_set!]; omega)
  · unfold writeLE32
    exact Array.getElem!_set!_self _ (off + 3) _ (by
      rw [Array.size_set!, Array.size_set!, Array.size_set!]; omega)



/-- Reading a byte outside the two bytes `writeLE16` wrote returns the original. -/
theorem writeLE16_get_ne (a : Array UInt8) (off v i : Nat)
    (h0 : i ≠ off) (h1 : i ≠ off + 1) : (writeLE16 a off v)[i]! = a[i]! := by
  unfold writeLE16
  rw [Array.getElem!_set!_ne _ (off + 1) i _ (by omega),
    Array.getElem!_set!_ne _ off i _ (by omega)]

/-- Reading a byte outside the four bytes `writeLE32` wrote returns the original. -/
theorem writeLE32_get_ne (a : Array UInt8) (off v i : Nat)
    (h0 : i ≠ off) (h1 : i ≠ off + 1) (h2 : i ≠ off + 2) (h3 : i ≠ off + 3) :
    (writeLE32 a off v)[i]! = a[i]! := by
  unfold writeLE32
  rw [Array.getElem!_set!_ne _ (off + 3) i _ (by omega),
    Array.getElem!_set!_ne _ (off + 2) i _ (by omega),
    Array.getElem!_set!_ne _ (off + 1) i _ (by omega),
    Array.getElem!_set!_ne _ off i _ (by omega)]


/-- Explicit specification of the shared little-endian 16-bit load kernel. -/
def readLE16Spec (a : Array UInt8) (off : Nat) : Nat :=
  (a[off]!.toNat) ||| (a[off + 1]!.toNat <<< 8)

theorem readLE16_eq_spec (a : Array UInt8) (off : Nat) :
    readLE16 a off = readLE16Spec a off := rfl



/-- Explicit specification of the shared little-endian 32-bit load kernel. -/
def readLE32Spec (a : Array UInt8) (off : Nat) : Nat :=
  (a[off]!.toNat) ||| (a[off + 1]!.toNat <<< 8) |||
  (a[off + 2]!.toNat <<< 16) ||| (a[off + 3]!.toNat <<< 24)

theorem readLE32_eq_spec (a : Array UInt8) (off : Nat) :
    readLE32 a off = readLE32Spec a off := rfl


end Dng