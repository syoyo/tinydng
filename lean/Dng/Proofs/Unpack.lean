import Dng.Codec.Unpack
import Dng.Proofs.Codec

/-!
# Sample unpacking and TIFF predictor properties

Machine-checked size invariants for `unpackBlock`, `unpredictH` (predictor 2),
and `unpredictFP` (predictor 3): every step updates the output buffer in place
via `Array.set!`, `writeLE16`, or `writeLE32`, preserving exact buffer length.
-/

namespace Dng

private theorem foldl_preserves_size {α : Type} (l : List α) (f : Array UInt8 → α → Array UInt8)
    (hf : ∀ a x, (f a x).size = a.size) (init : Array UInt8) :
    (l.foldl f init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), hf init x]

private theorem foldl_packed_preserves_size (l : List Nat)
    (f : (Array UInt8 × Nat × Nat × Nat) → Nat → (Array UInt8 × Nat × Nat × Nat))
    (hf : ∀ st x, (f st x).1.size = st.1.size)
    (init : Array UInt8 × Nat × Nat × Nat) :
    (l.foldl f init).1.size = init.1.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), hf init x]

/-- `unpackBlock` always produces `bw * bh * spp * outBytesFor bps` bytes. -/
theorem unpackBlock_size (src : ByteArray) (bw bh spp bps : Nat) (bigEndian invert1bit : Bool) :
    (unpackBlock src bw bh spp bps bigEndian invert1bit).size =
      bw * bh * spp * outBytesFor bps := by
  unfold unpackBlock
  dsimp only
  rw [foldl_preserves_size]
  · simp
  · intro out y
    split
    · exact foldl_preserves_size _ _ (fun a _ => by simp) out
    · split
      · exact foldl_preserves_size _ _ (fun a _ => writeLE16_size _ _ _) out
      · split
        · exact foldl_preserves_size _ _ (fun a _ => writeLE32_size _ _ _) out
        · apply foldl_packed_preserves_size
          intro st s
          unfold packedSampleStep
          dsimp only
          split <;> simp [writeLE16_size]

private theorem unpredictH_go8_size (w spp base c : Nat) (x prev : Nat) (buf : Array UInt8) :
    (unpredictH.go8 w spp base c x prev buf).size = buf.size := by
  unfold unpredictH.go8
  split
  · rw [unpredictH_go8_size]
    simp
  · rfl
termination_by w - x

private theorem unpredictH_go16_size (w spp base c : Nat) (x prev : Nat) (buf : Array UInt8) :
    (unpredictH.go16 w spp base c x prev buf).size = buf.size := by
  unfold unpredictH.go16
  split
  · rw [unpredictH_go16_size]
    simp [writeLE16_size]
  · rfl
termination_by w - x

private theorem unpredictH_go32_size (w spp base c : Nat) (x prev : Nat) (buf : Array UInt8) :
    (unpredictH.go32 w spp base c x prev buf).size = buf.size := by
  unfold unpredictH.go32
  split
  · rw [unpredictH_go32_size]
    simp [writeLE32_size]
  · rfl
termination_by w - x

/-- `unpredictH` (TIFF predictor 2) preserves buffer size. -/
theorem unpredictH_size (buf : Array UInt8) (w h spp bytes : Nat) :
    (unpredictH buf w h spp bytes).size = buf.size := by
  unfold unpredictH
  split
  · rfl
  · apply foldl_preserves_size
    intro b1 y
    apply foldl_preserves_size
    intro b2 c
    split
    · exact unpredictH_go8_size w spp _ c 1 _ b2
    · split
      · exact unpredictH_go16_size w spp _ c 1 _ b2
      · split
        · exact unpredictH_go32_size w spp _ c 1 _ b2
        · rfl

/-- `unpredictFP` (TIFF predictor 3) preserves buffer size. -/
theorem unpredictFP_size (buf : Array UInt8) (w h spp bytes : Nat) :
    (unpredictFP buf w h spp bytes).size = buf.size := by
  unfold unpredictFP
  split
  · rfl
  · apply foldl_preserves_size
    intro b1 y
    dsimp only
    rw [foldl_preserves_size _ _ (fun a _ => by
      apply foldl_preserves_size
      intro a2 _
      simp)]
    exact foldl_preserves_size _ _ (fun a _ => by simp) b1


/-- Explicit size specification for the shared unpack kernel. -/
def unpackBlockSpecSize (bw bh spp bps : Nat) : Nat :=
  bw * bh * spp * outBytesFor bps

theorem unpackBlock_eq_spec_size (src : ByteArray) (bw bh spp bps : Nat)
    (bigEndian invert1bit : Bool) :
    (unpackBlock src bw bh spp bps bigEndian invert1bit).size =
      unpackBlockSpecSize bw bh spp bps := by
  unfold unpackBlockSpecSize
  exact unpackBlock_size src bw bh spp bps bigEndian invert1bit



/-- Value-level boundary case for the unpack kernel: an empty block yields
an empty byte array. -/
theorem unpackBlock_bh_zero (src : ByteArray) (bw spp bps : Nat)
    (bigEndian invert1bit : Bool) :
    unpackBlock src bw 0 spp bps bigEndian invert1bit = #[] := by
  simp [unpackBlock]



/-- Value-level single-pixel 8-bit unpack case. -/
theorem unpackBlock_bps8_one_sample (src : ByteArray) :
    unpackBlock src 1 1 1 8 false false = #[src[0]!] := by
  simp [unpackBlock, outBytesFor, Array.setIfInBounds]



/-- Extract/set range-copy building block: setting one element and extracting
the prefix up to it is the old prefix with the new element pushed. -/
theorem set_extract_succ {α : Type} (a : Array α) (n : Nat) (v : α)
    (h : n < a.size) :
    (a.set! n v).extract 0 (n + 1) = (a.extract 0 n).push v := by
  ext i h1 h2
  · simp; omega
  · by_cases hi : i < n
    · have hne : n ≠ i := by omega
      have him : i < min n a.size := by omega
      simp only [Array.getElem_extract, Array.getElem_push, Nat.zero_add,
        Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds (hj := by omega) (i := n) (a := v) (j := i)]
      simp [hne, him]
    · have hi' : i = n := by
        have : i < n + 1 := by
          simpa [Array.size_push, Array.size_extract, Nat.min_eq_left (Nat.le_of_lt h)] using h2
        omega
      subst i
      simp [Array.getElem_extract, Array.getElem_push, Array.set!_eq_setIfInBounds,
        Array.getElem_setIfInBounds_self, Nat.min_eq_left (Nat.le_of_lt h), Nat.zero_add]



theorem foldl_set_size {α : Type} (l : List Nat) (f : Nat → α) (init : Array α) :
    (l.foldl (fun a i => a.set! i (f i)) init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init.set! x (f x))]
    simp

/-- Prefix extraction of a range fold of `set!` operations. -/
theorem foldl_set_range_extract {α : Type} (n m : Nat) (hm : n ≤ m)
    (f : Nat → α) (init : Array α) (hsize : init.size = m) :
    ((List.range n).foldl (fun a i => a.set! i (f i)) init).extract 0 n =
      (Array.range n).map f := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hm' : n ≤ m := by omega
    have hpre := ih hm' init hsize
    have hsz : ((List.range n).foldl (fun a i => a.set! i (f i)) init).size = m := by
      rw [foldl_set_size, hsize]
    rw [set_extract_succ _ _ _ (by omega)]
    rw [hpre]
    simp [Array.range_succ, Array.map_append]





/-- Value-level bps=8 unpack for one block row: the fold copies the source
prefix into the output row. -/
theorem unpackBlock_bps8_one_row (src : ByteArray) (bw spp : Nat) :
    unpackBlock src bw 1 spp 8 false false =
      (Array.range (bw * spp)).map (fun i => src[i]!) := by
  simp [unpackBlock, outBytesFor, Array.setIfInBounds]
  change ((List.range (bw * spp)).foldl (fun a i => a.set! i (src[i]!))
      (Array.replicate (bw * spp) 0)) = (Array.range (bw * spp)).map (fun i => src[i]!)
  have h := foldl_set_range_extract (n := bw * spp) (m := bw * spp) (by omega)
    (fun i => src[i]!) (Array.replicate (bw * spp) 0) (by simp)
  have hsz : ((List.range (bw * spp)).foldl (fun a i => a.set! i (src[i]!))
      (Array.replicate (bw * spp) 0)).size = bw * spp := by
    rw [foldl_set_size]
    simp
  rw [← Array.extract_eq_self_of_le (as := (List.range (bw * spp)).foldl
      (fun a i => a.set! i (src[i]!)) (Array.replicate (bw * spp) 0))
      (j := bw * spp) (h := by omega)]
  exact h



/-- Flattening a row-major nested range fold of `set!` operations. -/
theorem nested_rows_eq_flat {α : Type} (bh row : Nat) (f : Nat → α) (init : Array α) :
    ((List.range bh).foldl (fun out y =>
      (List.range row).foldl (fun out s =>
        out.set! (y * row + s) (f (y * row + s))) out) init)
    = ((List.range (bh * row)).foldl (fun out i => out.set! i (f i)) init) := by
  induction bh generalizing init with
  | zero => simp
  | succ bh ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, Nat.succ_mul, List.range_add, List.foldl_append]
    simp [List.foldl_map]



/-- General value-level bps=8 unpack: the decoder copies the source prefix
into the output. -/
theorem unpackBlock_bps8_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 8 false false =
      (Array.range (bw * bh * spp)).map (fun i => src[i]!) := by
  simp [unpackBlock, outBytesFor, Array.setIfInBounds]
  change ((List.range bh).foldl (fun out y =>
      (List.range (bw * spp)).foldl (fun out s =>
        out.set! (y * (bw * spp) + s) (src[y * (bw * spp) + s]!)) out)
      (Array.replicate (bw * bh * spp) 0)) =
    (Array.range (bw * bh * spp)).map (fun i => src[i]!)
  have h := nested_rows_eq_flat bh (bw * spp) (fun i => src[i]!)
      (Array.replicate (bw * bh * spp) 0)
  rw [h]
  have h2 := foldl_set_range_extract (n := bh * (bw * spp)) (m := bh * (bw * spp))
    (by omega) (fun i => src[i]!) (Array.replicate (bw * bh * spp) 0)
    (by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])
  have hsz : ((List.range (bh * (bw * spp))).foldl (fun a i => a.set! i (src[i]!))
      (Array.replicate (bw * bh * spp) 0)).size = bh * (bw * spp) := by
    rw [foldl_set_size]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [← Array.extract_eq_self_of_le (as := (List.range (bh * (bw * spp))).foldl
      (fun a i => a.set! i (src[i]!)) (Array.replicate (bw * bh * spp) 0))
      (j := bh * (bw * spp)) (h := by omega)]
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2



theorem uint8_and_255 (a : UInt8) : a &&& 255 = a := by
  bv_decide

theorem uint8_ofNat_and_255 (a : UInt8) :
    UInt8.ofNat (a.toNat &&& 255) = a := by
  rw [show a.toNat &&& 255 = a.toNat from by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (UInt8.toNat_lt a)]
  exact UInt8.ofNat_toNat



theorem uint8_ofNat_shift8 (a b : UInt8) :
    UInt8.ofNat (((b.toNat * 256 + a.toNat) >>> 8) &&& 255) = b := by
  apply UInt8.toNat_inj.1
  change (((b.toNat * 256 + a.toNat) >>> 8) &&& 255) % 256 = b.toNat
  have hb : b.toNat < 256 := by simpa using UInt8.toNat_lt b
  have ha : a.toNat < 256 := by simpa using UInt8.toNat_lt a
  have hshift : (b.toNat * 256 + a.toNat) >>> 8 = b.toNat := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
    rw [Nat.mul_comm b.toNat 256]
    rw [Nat.mul_add_div (m := 256) (by decide) b.toNat a.toNat]
    rw [Nat.div_eq_of_lt ha]
    omega
  rw [hshift]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [show 2 ^ 8 = 256 by decide]
  simp [Nat.mod_eq_of_lt hb]



theorem uint8_ofNat_shift8' (a b : UInt8) :
    UInt8.ofNat ((b.toNat * 256 + a.toNat) >>> 8) = b := by
  have hb : b.toNat < 256 := by simpa using UInt8.toNat_lt b
  have ha : a.toNat < 256 := by simpa using UInt8.toNat_lt a
  have hshift : (b.toNat * 256 + a.toNat) >>> 8 = b.toNat := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
    rw [Nat.mul_comm b.toNat 256]
    rw [Nat.mul_add_div (m := 256) (by decide) b.toNat a.toNat]
    rw [Nat.div_eq_of_lt ha]
    omega
  rw [hshift]
  exact UInt8.ofNat_toNat



theorem set2 (a b : UInt8) :
    (((Array.replicate 2 0).setIfInBounds 0 a).setIfInBounds 1 b) = #[a, b] := by
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hi : i = 0
    · subst i; simp [Array.getElem_setIfInBounds_self]
    · have hi1 : i = 1 := by
        have : i < 2 := by simpa using h2
        omega
      subst i; simp [Array.getElem_setIfInBounds_self]

/-- Value-level bps=16 little-endian single-sample unpack. -/
theorem unpackBlock_bps16_one_sample (src : ByteArray) :
    unpackBlock src 1 1 1 16 false false = #[src[0]!, src[1]!] := by
  simp [unpackBlock, outBytesFor, writeLE16, uint8_and_255, uint8_ofNat_shift8', set2]



theorem set4 (a b c d : UInt8) :
    ((((Array.replicate 4 0).setIfInBounds 0 a).setIfInBounds 1 b).setIfInBounds 2 c).setIfInBounds 3 d =
      #[a, b, c, d] := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp at h2
    by_cases h0 : i = 0
    · subst i; simp [Array.getElem_setIfInBounds_self]
    · have h1' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h1' with rfl | rfl | rfl <;> simp [Array.getElem_setIfInBounds_self]



theorem uint8_ofNat_shift16 (b2 b1 b0 : UInt8) :
    UInt8.ofNat (((b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) >>> 16) &&& 255) = b2 := by
  apply UInt8.toNat_inj.1
  change (((b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) >>> 16) &&& 255) % 256 = b2.toNat
  have hb2 : b2.toNat < 256 := by simpa using UInt8.toNat_lt b2
  have hb1 : b1.toNat < 256 := by simpa using UInt8.toNat_lt b1
  have hb0 : b0.toNat < 256 := by simpa using UInt8.toNat_lt b0
  have hlow : b1.toNat * 256 + b0.toNat < 65536 := by omega
  have hshift : (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) >>> 16 = b2.toNat := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 16 = 65536 by decide]
    rw [show b2.toNat * 65536 + b1.toNat * 256 + b0.toNat =
      b2.toNat * 65536 + (b1.toNat * 256 + b0.toNat) by omega]
    rw [Nat.mul_comm b2.toNat 65536]
    rw [Nat.mul_add_div (m := 65536) (by decide) b2.toNat (b1.toNat * 256 + b0.toNat)]
    rw [Nat.div_eq_of_lt hlow]
    omega
  rw [hshift]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [show 2 ^ 8 = 256 by decide]
  simp [Nat.mod_eq_of_lt hb2]



theorem high_byte (x y k : Nat) (hy : y < 2 ^ k) :
    (x * 2 ^ k + y) / 2 ^ k = x := by
  rw [Nat.mul_comm, Nat.mul_add_div (m := 2 ^ k) (Nat.pow_pos (by decide)) x y,
    Nat.div_eq_of_lt hy, Nat.add_zero]

theorem and_255_of_lt (x : Nat) (h : x < 256) : x &&& 255 = x := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by simpa using h)

theorem uint8_ofNat_and_255_nat (x : Nat) :
    UInt8.ofNat (x &&& 255) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.1
  change (x &&& 255) % 256 = x % 256
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 8 = 256 by decide]
  simp

/-! ### bps=32 byte extraction

The `writeLE32` little-endian store extracts bytes 8/16/24 bits into the packed
4-term value.  The straightforward `change … % 256` followed by `omega` over the
full 4-term sum drove elaboration to ~15 GB, so the proofs below peel the sum
one 256-radix digit at a time using explicit `Nat.mul_add_div`/`Nat.mul_add_mod`
rewrites and pre-proved reassociations. -/

theorem peel_mod (m b : Nat) (hb : b < 256) : (m * 256 + b) % 256 = b := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_comm m (2 ^ 8), Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hb

theorem peel_div (m b : Nat) (hb : b < 256) : (m * 256 + b) / 256 = m := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_comm m (2 ^ 8)]
  rw [Nat.mul_add_div (by decide : 0 < 2 ^ 8)]
  rw [Nat.div_eq_of_lt (by rw [show (2 ^ 8 : Nat) = 256 by decide]; exact hb)]
  simp

theorem reassoc_low (a b c d : Nat) :
    a * 16777216 + b * 65536 + c * 256 + d = (a * 65536 + b * 256 + c) * 256 + d := by
  rw [Nat.add_mul, Nat.add_mul]
  rw [show a * 16777216 = a * 65536 * 256 by
        rw [show (16777216 : Nat) = 65536 * 256 by decide, Nat.mul_assoc]]
  rw [show b * 65536 = b * 256 * 256 by
        rw [show (65536 : Nat) = 256 * 256 by decide, Nat.mul_assoc]]

theorem reassoc_mid (a b c d : Nat) :
    a * 16777216 + b * 65536 + c * 256 + d = (a * 256 + b) * 65536 + (c * 256 + d) := by
  rw [Nat.add_mul]
  rw [show a * 16777216 = a * 256 * 65536 by
        rw [show (16777216 : Nat) = 256 * 65536 by decide, Nat.mul_assoc]]
  rw [show (a * 256 * 65536 + b * 65536) = (a * 256 + b) * 65536 by rw [Nat.add_mul]]
  rw [← Nat.add_assoc]

theorem uint8_ofNat_shift24 (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat ((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 24) = b3 := by
  have hb3 : b3.toNat < 256 := by simpa using UInt8.toNat_lt b3
  have hb2 : b2.toNat < 256 := by simpa using UInt8.toNat_lt b2
  have hb1 : b1.toNat < 256 := by simpa using UInt8.toNat_lt b1
  have hb0 : b0.toNat < 256 := by simpa using UInt8.toNat_lt b0
  have hlow : b2.toNat * 65536 + b1.toNat * 256 + b0.toNat < 2 ^ 24 := by omega
  have hshift :
      (b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) >>> 24
        = b3.toNat := by
    rw [Nat.shiftRight_eq_div_pow, show 16777216 = 2 ^ 24 by decide]
    rw [show b3.toNat * 2 ^ 24 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat =
      b3.toNat * 2 ^ 24 + (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) by omega]
    rw [high_byte _ _ 24 hlow]
  rw [hshift]
  exact UInt8.ofNat_toNat

theorem uint8_ofNat_shift24_and (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat (((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 24) &&& 255) = b3 := by
  rw [uint8_ofNat_and_255_nat]
  exact uint8_ofNat_shift24 b3 b2 b1 b0

/-- Second byte of the packed 4-term little-endian value. -/
theorem uint8_ofNat_shift8_32 (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat ((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 8) = b1 := by
  have hb0 : b0.toNat < 256 := by simpa using UInt8.toNat_lt b0
  have hb1 : b1.toNat < 256 := by simpa using UInt8.toNat_lt b1
  have hV := reassoc_low b3.toNat b2.toNat b1.toNat b0.toNat
  have hA : b3.toNat * 65536 + b2.toNat * 256 + b1.toNat
      = (b3.toNat * 256 + b2.toNat) * 256 + b1.toNat := by
    rw [Nat.add_mul, Nat.mul_assoc]
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 by decide, hV,
    peel_div _ _ hb0, hA, peel_mod _ _ hb1]

/-- Third byte of the packed 4-term little-endian value. -/
theorem uint8_ofNat_shift16_32 (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat ((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 16) = b2 := by
  have hb1 : b1.toNat < 256 := by simpa using UInt8.toNat_lt b1
  have hb0 : b0.toNat < 256 := by simpa using UInt8.toNat_lt b0
  have hb2 : b2.toNat < 256 := by simpa using UInt8.toNat_lt b2
  have hV := reassoc_mid b3.toNat b2.toNat b1.toNat b0.toNat
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 16 : Nat) = 65536 by decide, hV]
  rw [Nat.mul_comm (b3.toNat * 256 + b2.toNat) 65536,
    Nat.mul_add_div (by decide : 0 < 65536)]
  rw [Nat.div_eq_of_lt (by omega), Nat.add_zero, peel_mod _ _ hb2]

/-- Value-level bps=32 little-endian single-sample unpack. -/
theorem unpackBlock_bps32_one_sample (src : ByteArray) :
    unpackBlock src 1 1 1 32 false false = #[src[0]!, src[1]!, src[2]!, src[3]!] := by
  simp [unpackBlock, outBytesFor, writeLE32, uint8_and_255,
    uint8_ofNat_shift8_32, uint8_ofNat_shift16_32, uint8_ofNat_shift24, set4]

/-- Value-level bps=32 big-endian single-sample unpack: big-endian input bytes
are reversed into the little-endian `writeLE32` store, so the output is the
input quad in reverse order. -/
theorem unpackBlock_bps32_one_sample_be (src : ByteArray) :
    unpackBlock src 1 1 1 32 true false = #[src[3]!, src[2]!, src[1]!, src[0]!] := by
  simp [unpackBlock, outBytesFor, writeLE32, uint8_and_255,
    uint8_ofNat_shift8_32, uint8_ofNat_shift16_32, uint8_ofNat_shift24, set4]

/-! ### Multi-byte extract/set building blocks (P4.3) -/

/-- Peeling two `set!`s off a prefix extract: two adjacent writes push two
elements. -/
theorem set2_extract_succ {α : Type} (a : Array α) (n : Nat) (x y : α)
    (h : n + 1 < a.size) :
    (((a.set! n x).set! (n + 1) y).extract 0 (n + 2)) =
      ((a.extract 0 n).push x).push y := by
  have h1 : n < a.size := by omega
  have hb : n + 1 < (a.set! n x).size := by simpa using h
  have step1 := set_extract_succ (a.set! n x) (n + 1) y hb
  have step0 := set_extract_succ a n x h1
  rw [show n + 2 = (n + 1) + 1 by omega, step1,
    show (a.set! n x).extract 0 (n + 1) = (a.extract 0 n).push x by
      rw [show n + 1 = n + 1 by rfl]; exact step0]

/-- Peeling four `set!`s off a prefix extract. -/
theorem set4_extract_succ {α : Type} (a : Array α) (n : Nat) (x y z w : α)
    (h : n + 3 < a.size) :
    ((((a.set! n x).set! (n + 1) y).set! (n + 2) z).set! (n + 3) w).extract 0 (n + 4) =
      ((((a.extract 0 n).push x).push y).push z).push w := by
  have h0 : n < a.size := by omega
  have h1 : n + 1 < (a.set! n x).size := by simp; omega
  have h2 : n + 2 < ((a.set! n x).set! (n + 1) y).size := by simp; omega
  have h3 : n + 3 < (((a.set! n x).set! (n + 1) y).set! (n + 2) z).size := by simp; omega
  have s0 := set_extract_succ a n x h0
  have s1 := set_extract_succ (a.set! n x) (n+1) y h1
  have s2 := set_extract_succ ((a.set! n x).set! (n+1) y) (n+2) z h2
  have s3 := set_extract_succ (((a.set! n x).set! (n+1) y).set! (n+2) z) (n+3) w h3
  rw [show n + 4 = (n+3) + 1 by omega, s3,
      show n + 3 = (n+2) + 1 by omega, s2,
      show n + 2 = (n+1) + 1 by omega, s1,
      show n + 1 = n + 1 by rfl, s0]

/-! ### bps=16 value-level unpack (P4.4)

For little-endian source, `writeLE16 out o (lo*256 + hi)` writes back exactly
the bytes `hi` and `lo` at `o` and `o+1`, so the whole bps=16 little-endian
unpack is an identity copy of the source prefix. -/

/-- Low byte of `b*256 + a` is `a`. -/
theorem writeLE16_low (a b : UInt8) :
    UInt8.ofNat ((b.toNat * 256 + a.toNat) &&& 255) = a := by
  rw [uint8_ofNat_and_255_nat]
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  have ha : a.toNat < 256 := UInt8.toNat_lt a
  rw [show (2 ^ 8 : Nat) = 256 by decide, peel_mod b.toNat a.toNat ha]

/-- The little-endian store of `b*256 + a` writes `a` then `b`. -/
theorem writeLE16_eq (out : Array UInt8) (o : Nat) (a b : UInt8) :
    writeLE16 out o (b.toNat * 256 + a.toNat)
      = (out.set! o a).set! (o+1) b := by
  simp only [writeLE16, uint8_ofNat_shift8, writeLE16_low]

/-- A `range m` fold of two adjacent `set!`s at `base + 2*s` is the flat
`range (m*2)` fold of single `set!`s at `base + j`. -/
theorem foldl_set2_pairs {α : Type} (m base : Nat) (h : Nat → α) (init : Array α) :
    ((List.range m).foldl (fun a s =>
        (a.set! (base + s*2) (h (base + s*2))).set! (base + s*2 + 1) (h (base + s*2+1))) init)
    = ((List.range (m*2)).foldl (fun a j => a.set! (base + j) (h (base + j))) init) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, show (m+1)*2 = m*2 + 2 by omega]
    rw [List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_assoc]

/-- Pointwise-equal step functions give equal `foldl`s. -/
theorem foldl_congr {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ b a, f b a = g b a) : ∀ init, List.foldl f init l = List.foldl g init l := by
  induction l with
  | nil => intro init; rfl
  | cons x xs ih => intro init; simp only [List.foldl_cons, h, ih]

/-- General value-level bps=16 little-endian unpack: the output is the source
prefix, byte for byte. -/
theorem unpackBlock_bps16_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 16 false false =
      (Array.range (bw * bh * spp * 2)).map (fun i => src[i]!) := by
  simp only [unpackBlock, outBytesFor, show (16 / 8 : Nat) = 2 by decide]
  simp only [Nat.reduceLeDiff, Nat.reduceBEq, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, if_false, if_true]
  have hrow : ∀ (out : Array UInt8) (y : Nat),
      (List.range (bw*spp)).foldl (fun out s =>
        writeLE16 out (y*(bw*spp*2) + s*2)
          (src[y*(bw*spp*2) + s*2+1]!.toNat * 256 + src[y*(bw*spp*2) + s*2]!.toNat)) out
      = ((List.range ((bw*spp)*2)).foldl
          (fun a j => a.set! (y*(bw*spp*2) + j) (src[y*(bw*spp*2) + j]!)) out) := by
    intro out y
    rw [← foldl_set2_pairs (bw*spp) (y*(bw*spp*2)) (fun j => src[j]!) out]
    rw [foldl_congr]
    intro b s
    rw [writeLE16_eq]
  have wrev : ∀ (y : Nat), y*(bw*spp)*2 = y*(bw*spp*2) := fun y => by rw [Nat.mul_assoc]
  simp only [wrev]
  rw [foldl_congr (List.range bh) _ _ hrow]
  rw [nested_rows_eq_flat bh (bw*spp*2) (fun i => src[i]!)
    (Array.replicate (bw*bh*spp*2) 0)]
  rw [show bh*(bw*spp*2) = bw*bh*spp*2 by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
  have h := foldl_set_range_extract (n := bw*bh*spp*2) (m := bw*bh*spp*2) (by omega)
    (fun j => src[j]!) (Array.replicate (bw*bh*spp*2) 0) (by simp)
  have hsz : ((List.range (bw*bh*spp*2)).foldl (fun a j => a.set! j (src[j]!))
      (Array.replicate (bw*bh*spp*2) 0)).size = bw*bh*spp*2 := by
    rw [foldl_set_size]; simp
  rw [← Array.extract_eq_self_of_le (as := (List.range (bw*bh*spp*2)).foldl
      (fun a j => a.set! j (src[j]!)) (Array.replicate (bw*bh*spp*2) 0))
      (j := bw*bh*spp*2) (h := by omega)]
  exact h

/-! ### bps=32 value-level unpack (P4.5)

As with bps=16, the little-endian `writeLE32` of a little-endian-packed sample
writes the four bytes back to the same offsets, so the bps=32 little-endian
unpack is an identity copy of the source prefix. -/

/-- Low byte of the packed 4-term little-endian value is `b0`. -/
theorem uint8_ofNat_low (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat (b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) = b0 := by
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
  rw [show (2 ^ 8 : Nat) = 256 by decide]
  rw [show b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat
        = (b3.toNat * 65536 + b2.toNat * 256 + b1.toNat) * 256 + b0.toNat by omega]
  rw [peel_mod _ _ hb0]

/-- The little-endian store of the packed value writes `b0,b1,b2,b3` in order. -/
theorem writeLE32_eq (out : Array UInt8) (o : Nat) (b3 b2 b1 b0 : UInt8) :
    writeLE32 out o (b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat)
      = (((out.set! o b0).set! (o+1) b1).set! (o+2) b2).set! (o+3) b3 := by
  simp only [writeLE32, uint8_ofNat_and_255_nat,
    uint8_ofNat_shift8_32, uint8_ofNat_shift16_32, uint8_ofNat_shift24, uint8_ofNat_low]

/-- A `range m` fold of four adjacent `set!`s at `base + 4*s` is the flat
`range (m*4)` fold of single `set!`s at `base + j`. -/
theorem foldl_set4_quads {α : Type} (m base : Nat) (h : Nat → α) (init : Array α) :
    ((List.range m).foldl (fun a s =>
        (((a.set! (base + s*4) (h (base + s*4))).set! (base + s*4 + 1) (h (base + s*4+1))).set!
          (base + s*4 + 2) (h (base + s*4+2))).set! (base + s*4 + 3) (h (base + s*4+3))) init)
    = ((List.range (m*4)).foldl (fun a j => a.set! (base + j) (h (base + j))) init) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, show (m+1)*4 = m*4 + 4 by omega]
    rw [List.range_succ, List.foldl_append, List.range_succ, List.foldl_append,
        List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_assoc]

/-- General value-level bps=32 little-endian unpack: the output is the source
prefix, byte for byte. -/
theorem unpackBlock_bps32_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 32 false false =
      (Array.range (bw * bh * spp * 4)).map (fun i => src[i]!) := by
  simp only [unpackBlock, outBytesFor, show (32 / 8 : Nat) = 4 by decide]
  simp only [Nat.reduceLeDiff, Nat.reduceBEq, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, if_false, if_true]
  have hrow : ∀ (out : Array UInt8) (y : Nat),
      (List.range (bw*spp)).foldl (fun out s =>
        writeLE32 out (y*(bw*spp*4) + s*4)
          (src[y*(bw*spp*4) + s*4+3]!.toNat*16777216 + src[y*(bw*spp*4) + s*4+2]!.toNat*65536
            + src[y*(bw*spp*4) + s*4+1]!.toNat*256 + src[y*(bw*spp*4) + s*4]!.toNat)) out
      = ((List.range ((bw*spp)*4)).foldl
          (fun a j => a.set! (y*(bw*spp*4) + j) (src[y*(bw*spp*4) + j]!)) out) := by
    intro out y
    rw [← foldl_set4_quads (bw*spp) (y*(bw*spp*4)) (fun j => src[j]!) out]
    rw [Dng.foldl_congr]
    intro b s
    rw [writeLE32_eq]
  have wrev : ∀ (y : Nat), y*(bw*spp)*4 = y*(bw*spp*4) := fun y => by rw [Nat.mul_assoc]
  simp only [wrev]
  rw [Dng.foldl_congr (List.range bh) _ _ hrow]
  rw [nested_rows_eq_flat bh (bw*spp*4) (fun i => src[i]!)
    (Array.replicate (bw*bh*spp*4) 0)]
  rw [show bh*(bw*spp*4) = bw*bh*spp*4 by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
  have h := foldl_set_range_extract (n := bw*bh*spp*4) (m := bw*bh*spp*4) (by omega)
    (fun j => src[j]!) (Array.replicate (bw*bh*spp*4) 0) (by simp)
  have hsz : ((List.range (bw*bh*spp*4)).foldl (fun a j => a.set! j (src[j]!))
      (Array.replicate (bw*bh*spp*4) 0)).size = bw*bh*spp*4 := by
    rw [foldl_set_size]; simp
  rw [← Array.extract_eq_self_of_le (as := (List.range (bw*bh*spp*4)).foldl
      (fun a j => a.set! j (src[j]!)) (Array.replicate (bw*bh*spp*4) 0))
      (j := bw*bh*spp*4) (h := by omega)]
  exact h

/-! ### bps=16/32 big-endian value-level unpack (P4.4/P4.5 BE)

Big-endian input reverses each sample's bytes into the little-endian store, so
the big-endian unpack emits each sample's bytes in reverse order.  For bps=16
that is an adjacent-byte swap; for bps=32 it is a 4-byte reversal. -/

/-- Low byte of `a*256 + b` is `b`. -/
theorem u8_ofNat_lo8 (a b : UInt8) :
    UInt8.ofNat (a.toNat * 256 + b.toNat) = b := by
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  rw [show (2 ^ 8 : Nat) = 256 by decide, peel_mod a.toNat b.toNat hb]

/-- High byte of `a*256 + b` is `a`. -/
theorem u8_ofNat_shift8_be (a b : UInt8) :
    UInt8.ofNat ((a.toNat * 256 + b.toNat) >>> 8) = a := by
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have ha : a.toNat < 256 := UInt8.toNat_lt a
  rw [show (2 ^ 8 : Nat) = 256 by decide]
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 by decide, peel_div _ _ hb,
      Nat.mod_eq_of_lt ha]

/-- The little-endian store of `a*256 + b` writes `b` then `a` (a swap). -/
theorem writeLE16_be (out : Array UInt8) (o : Nat) (a b : UInt8) :
    writeLE16 out o (a.toNat * 256 + b.toNat)
      = (out.set! o b).set! (o+1) a := by
  simp only [writeLE16, uint8_ofNat_and_255_nat, u8_ofNat_shift8_be, u8_ofNat_lo8]

/-- A `range m` fold of swapped adjacent `set!`s at `base + 2*s` is a flat
`range (m*2)` fold with the per-index swap `if j%2=0 then j+1 else j-1`. -/
theorem foldl_set2_swap {α : Type} (m base : Nat) (h : Nat → α) (init : Array α) :
    ((List.range m).foldl (fun a s =>
        (a.set! (base + s*2) (h (base + s*2+1))).set! (base + s*2 + 1) (h (base + s*2))) init)
    = ((List.range (m*2)).foldl (fun a j => a.set! (base + j)
        (h (base + (if j % 2 = 0 then j+1 else j-1)))) init) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, show (m+1)*2 = m*2 + 2 by omega]
    rw [List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_assoc]
    congr 3
    · rw [if_pos (by omega)]
    · congr 2; rw [if_neg (by omega)]; omega

/-- `(y*row) % 2 = 0` when `row` is even. -/
theorem even_mul_mod (y row : Nat) (h : row % 2 = 0) : (y * row) % 2 = 0 := by
  have h1 : row = 2 * (row / 2) := by omega
  rw [h1, Nat.mul_left_comm y 2 (row / 2), Nat.mul_mod_right]

/-- Adding an even multiple preserves parity. -/
theorem parity_mod (row y j : Nat) (hrow : row % 2 = 0) : (y*row + j) % 2 = j % 2 := by
  rw [Nat.add_mod, even_mul_mod y row hrow, Nat.zero_add, Nat.mod_mod]

/-- Dividing out an even multiple commutes with the pair index. -/
theorem parity_div (row y j : Nat) (hrow : row % 2 = 0) :
    (y*row+j)/2*2 = y*row + (j/2)*2 := by
  have h1 : (y*row+j)/2*2 = (y*row+j) - (y*row+j)%2 := by
    have := Nat.div_add_mod (y*row+j) 2; omega
  have h2 : (j/2)*2 = j - j%2 := by
    have := Nat.div_add_mod j 2; omega
  rw [h1, h2, parity_mod row y j hrow]; omega

/-- A per-row adjacent swap equals the global adjacent swap when the row length
is even. -/
theorem swap_global (row y j : Nat) (hrow : row % 2 = 0) :
    y*row + (if j % 2 = 0 then j+1 else j-1)
    = ((y*row + j)/2)*2 + (if (y*row+j) % 2 = 0 then 1 else 0) := by
  rw [parity_div row y j hrow, parity_mod row y j hrow]
  split <;> omega

/-- General value-level bps=16 big-endian unpack: output byte `j` is the source
byte from `(j/2)*2`, offset by `1` exactly when `j` is even (adjacent swap). -/
theorem unpackBlock_bps16_be_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 16 true false =
      (Array.range (bw * bh * spp * 2)).map (fun j =>
        src[(j/2)*2 + (if j % 2 = 0 then 1 else 0)]!) := by
  simp only [unpackBlock, outBytesFor, show (16 / 8 : Nat) = 2 by decide]
  simp only [Nat.reduceLeDiff, Nat.reduceBEq, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.false_eq_true, if_false, if_true]
  have hrow : ∀ (out : Array UInt8) (y : Nat),
      (List.range (bw*spp)).foldl (fun out s =>
        writeLE16 out (y*(bw*spp*2) + s*2)
          (src[y*(bw*spp*2) + s*2]!.toNat * 256 + src[y*(bw*spp*2) + s*2+1]!.toNat)) out
      = ((List.range ((bw*spp)*2)).foldl (fun a j => a.set! (y*(bw*spp*2) + j)
          (src[y*(bw*spp*2) + (if j % 2 = 0 then j+1 else j-1)]!)) out) := by
    intro out y
    rw [← foldl_set2_swap (bw*spp) (y*(bw*spp*2)) (fun j => src[j]!) out]
    rw [Dng.foldl_congr]
    intro b s
    rw [writeLE16_be]
  have wrev : ∀ (y : Nat), y*(bw*spp)*2 = y*(bw*spp*2) := fun y => by rw [Nat.mul_assoc]
  simp only [wrev]
  rw [Dng.foldl_congr (List.range bh) _ _ hrow]
  have hglob : ∀ (y j : Nat), y*(bw*spp*2) + (if j % 2 = 0 then j+1 else j-1)
      = ((y*(bw*spp*2) + j)/2)*2 + (if (y*(bw*spp*2)+j) % 2 = 0 then 1 else 0) :=
    fun y j => swap_global (bw*spp*2) y j (by omega)
  simp only [hglob]
  rw [nested_rows_eq_flat bh (bw*spp*2) (fun i => src[(i/2)*2 + (if i % 2 = 0 then 1 else 0)]!)
    (Array.replicate (bw*bh*spp*2) 0)]
  rw [show bh*(bw*spp*2) = bw*bh*spp*2 by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
  have h := foldl_set_range_extract (n := bw*bh*spp*2) (m := bw*bh*spp*2) (by omega)
    (fun i => src[(i/2)*2 + (if i % 2 = 0 then 1 else 0)]!) (Array.replicate (bw*bh*spp*2) 0) (by simp)
  have hsz : ((List.range (bw*bh*spp*2)).foldl (fun a j => a.set! j (src[(j/2)*2 + (if j % 2 = 0 then 1 else 0)]!))
      (Array.replicate (bw*bh*spp*2) 0)).size = bw*bh*spp*2 := by
    rw [foldl_set_size]; simp
  rw [← Array.extract_eq_self_of_le (as := (List.range (bw*bh*spp*2)).foldl
      (fun a j => a.set! j (src[(j/2)*2 + (if j % 2 = 0 then 1 else 0)]!)) (Array.replicate (bw*bh*spp*2) 0))
      (j := bw*bh*spp*2) (h := by omega)]
  exact h

/-- The little-endian store of a big-endian-packed value writes `b3,b2,b1,b0`
(a 4-byte reversal). -/
theorem writeLE32_be_eq (out : Array UInt8) (o : Nat) (b0 b1 b2 b3 : UInt8) :
    writeLE32 out o (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)
      = (((out.set! o b3).set! (o+1) b2).set! (o+2) b1).set! (o+3) b0 := by
  simp only [writeLE32, uint8_ofNat_and_255_nat,
    uint8_ofNat_shift8_32, uint8_ofNat_shift16_32, uint8_ofNat_shift24, uint8_ofNat_low]

/-- A `range m` fold of 4-byte-reversed `set!`s at `base + 4*s` is a flat
`range (m*4)` fold with the 4-byte reversal permutation
`(j - j%4) + (3 - j%4)`. -/
theorem foldl_set4_swap {α : Type} (m base : Nat) (h : Nat → α) (init : Array α) :
    ((List.range m).foldl (fun a s =>
        (((a.set! (base + s*4) (h (base + s*4+3))).set! (base + s*4 + 1) (h (base + s*4+2))).set!
          (base + s*4 + 2) (h (base + s*4+1))).set! (base + s*4 + 3) (h (base + s*4))) init)
    = ((List.range (m*4)).foldl (fun a j => a.set! (base + j)
        (h (base + (j - j%4) + (3 - j%4)))) init) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, show (m+1)*4 = m*4 + 4 by omega]
    rw [List.range_succ, List.foldl_append, List.range_succ, List.foldl_append,
        List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.add_assoc]
    congr 5 <;> (try (rw [show ∀ k, k < 4 → ((m*4+k) % 4) = k by intro k hk; omega]))
    all_goals omega

/-- A per-row 4-byte reversal equals the global one when the row length is a
multiple of 4. -/
theorem swap4_global (row y j : Nat) (hrow : row % 4 = 0) :
    y*row + (j - j%4 + (3 - j%4))
    = ((y*row+j) - (y*row+j)%4) + (3 - (y*row+j)%4) := by
  have h1 : row = 4*(row/4) := by omega
  have hj4 : j%4 < 4 := Nat.mod_lt _ (by decide)
  have key : (y*row + j) % 4 = j % 4 := by
    rw [h1, Nat.mul_left_comm y 4 (row/4), Nat.add_comm]
    rw [show 4*(y*(row/4)) = (y*(row/4))*4 by rw [Nat.mul_comm]]
    rw [Nat.add_mul_mod_self_right]
  rw [key]; omega

/-- Goal-form corollary of `swap4_global` with left-associated addition. -/
theorem swap4_global' (row y j : Nat) (hrow : row % 4 = 0) :
    y*row + (j - j%4) + (3 - j%4)
    = ((y*row+j) - (y*row+j)%4) + (3 - (y*row+j)%4) := by
  have e : y*row + (j - j%4) + (3 - j%4) = y*row + (j - j%4 + (3 - j%4)) := by omega
  rw [e]; exact swap4_global row y j hrow

/-- General value-level bps=32 big-endian unpack: output byte `j` is the source
byte with the low two bits reversed (`(j - j%4) + (3 - j%4)`). -/
theorem unpackBlock_bps32_be_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 32 true false =
      (Array.range (bw * bh * spp * 4)).map (fun j =>
        src[(j - j%4) + (3 - j%4)]!) := by
  simp only [unpackBlock, outBytesFor, show (32 / 8 : Nat) = 4 by decide]
  simp only [Nat.reduceLeDiff, Nat.reduceBEq, Bool.or_false, Bool.true_or,
    Bool.false_or, Bool.false_eq_true, if_false, if_true]
  have hrow : ∀ (out : Array UInt8) (y : Nat),
      (List.range (bw*spp)).foldl (fun out s =>
        writeLE32 out (y*(bw*spp*4) + s*4)
          (src[y*(bw*spp*4)+s*4]!.toNat*16777216 + src[y*(bw*spp*4)+s*4+1]!.toNat*65536
            + src[y*(bw*spp*4)+s*4+2]!.toNat*256 + src[y*(bw*spp*4)+s*4+3]!.toNat)) out
      = ((List.range ((bw*spp)*4)).foldl (fun a j => a.set! (y*(bw*spp*4) + j)
          (src[y*(bw*spp*4) + (j - j%4) + (3 - j%4)]!)) out) := by
    intro out y
    have h1 : (List.range (bw*spp)).foldl (fun out s =>
          writeLE32 out (y*(bw*spp*4) + s*4)
            (src[y*(bw*spp*4)+s*4]!.toNat*16777216 + src[y*(bw*spp*4)+s*4+1]!.toNat*65536
              + src[y*(bw*spp*4)+s*4+2]!.toNat*256 + src[y*(bw*spp*4)+s*4+3]!.toNat)) out
        = (List.range (bw*spp)).foldl (fun a s =>
          (((a.set! (y*(bw*spp*4) + s*4) (src[y*(bw*spp*4) + s*4+3]!)).set!
            (y*(bw*spp*4) + s*4 + 1) (src[y*(bw*spp*4) + s*4+2]!)).set!
            (y*(bw*spp*4) + s*4 + 2) (src[y*(bw*spp*4) + s*4+1]!)).set!
            (y*(bw*spp*4) + s*4 + 3) (src[y*(bw*spp*4) + s*4]!)) out := by
      apply Dng.foldl_congr
      intro b s
      rw [Dng.writeLE32_be_eq]
    rw [h1, foldl_set4_swap (bw*spp) (y*(bw*spp*4)) (fun j => src[j]!) out]
  have wrev : ∀ (y : Nat), y*(bw*spp)*4 = y*(bw*spp*4) := fun y => by rw [Nat.mul_assoc]
  simp only [wrev]
  rw [Dng.foldl_congr (List.range bh) _ _ hrow]
  have hglob : ∀ (y j : Nat), y*(bw*spp*4) + (j - j%4) + (3 - j%4)
      = ((y*(bw*spp*4)+j) - (y*(bw*spp*4)+j)%4) + (3 - (y*(bw*spp*4)+j)%4) := by
    intro y j
    rw [show bw*spp*4 = (bw*spp)*4 by rw [Nat.mul_assoc]] at *
    exact swap4_global' ((bw*spp)*4) y j (by omega)
  simp only [hglob]
  rw [nested_rows_eq_flat bh ((bw*spp)*4) (fun i => src[(i - i%4) + (3 - i%4)]!)
    (Array.replicate (bw*bh*spp*4) 0)]
  rw [show bh*((bw*spp)*4) = bw*bh*spp*4 by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
  have h := foldl_set_range_extract (n := bw*bh*spp*4) (m := bw*bh*spp*4) (by omega)
    (fun i => src[(i - i%4) + (3 - i%4)]!) (Array.replicate (bw*bh*spp*4) 0) (by simp)
  have hsz : ((List.range (bw*bh*spp*4)).foldl (fun a j => a.set! j (src[(j - j%4) + (3 - j%4)]!))
      (Array.replicate (bw*bh*spp*4) 0)).size = bw*bh*spp*4 := by
    rw [foldl_set_size]; simp
  rw [← Array.extract_eq_self_of_le (as := (List.range (bw*bh*spp*4)).foldl
      (fun a j => a.set! j (src[(j - j%4) + (3 - j%4)]!)) (Array.replicate (bw*bh*spp*4) 0))
      (j := bw*bh*spp*4) (h := by omega)]
  exact h


/-- Combine a `k`-byte little-endian value with one more byte above it. -/
theorem or_shift8_add (x y k : Nat) (hx : x < 2 ^ (8 * k)) (hy : y < 256) :
    x ||| (y <<< (8 * k)) = x + y * 2 ^ (8 * k) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm y, Nat.or_comm, Nat.add_comm x,
    ← Nat.two_pow_add_eq_or_of_lt (i := 8 * k) hx y]

theorem u8_lt_256 (x : UInt8) : x.toNat < 256 := by
  have h := UInt8.toNat_lt x
  have : (2 : Nat) ^ 8 = 256 := by decide
  omega

theorem readLE16_eq_add (a : Array UInt8) (off : Nat) :
    readLE16 a off = a[off]!.toNat + a[off + 1]!.toNat * 256 := by
  unfold readLE16
  have h := or_shift8_add (a[off]!.toNat) (a[off + 1]!.toNat) 1
    (by simpa using u8_lt_256 a[off]!) (u8_lt_256 a[off + 1]!)
  simpa using h

theorem readLE32_eq_add (a : Array UInt8) (off : Nat) :
    readLE32 a off = a[off]!.toNat + a[off + 1]!.toNat * 256 +
      a[off + 2]!.toNat * 65536 + a[off + 3]!.toNat * 16777216 := by
  unfold readLE32
  have h01 : a[off]!.toNat ||| (a[off + 1]!.toNat <<< 8) =
      a[off]!.toNat + a[off + 1]!.toNat * 256 := readLE16_eq_add a off
  rw [h01]
  have h12 : a[off]!.toNat + a[off + 1]!.toNat * 256 < 2 ^ 16 := by
    have h0 := u8_lt_256 a[off]!
    have h1 := u8_lt_256 a[off + 1]!
    omega
  rw [or_shift8_add _ _ 2 h12 (u8_lt_256 _)]
  have h23 : a[off]!.toNat + a[off + 1]!.toNat * 256 + a[off + 2]!.toNat * 65536 < 2 ^ 24 := by
    have h0 := u8_lt_256 a[off]!
    have h1 := u8_lt_256 a[off + 1]!
    have h2 := u8_lt_256 a[off + 2]!
    omega
  rw [or_shift8_add _ _ 3 h23 (u8_lt_256 _)]

theorem readLE16_writeLE16 (a : Array UInt8) (off v : Nat) (h : off + 1 < a.size)
    (hv : v < 65536) :
    readLE16 (writeLE16 a off v) off = v := by
  obtain ⟨h0, h1⟩ := writeLE16_get a off v h
  rw [readLE16_eq_add, h0, h1, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have hv1 : (v >>> 8) % 2 ^ 8 = v / 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h256 : (2 : Nat) ^ 8 = 256 := by decide
    rw [h256, Nat.mod_eq_of_lt]
    omega
  rw [Nat.mod_mod, hv1]
  have hfin : v % 256 + v / 256 % 256 * 256 = v := by
    rw [Nat.mod_eq_of_lt (by omega : v / 256 < 256), Nat.mul_comm]
    exact Nat.mod_add_div v 256
  exact hfin

end Dng

namespace Dng

theorem readLE32_writeLE32 (a : Array UInt8) (off v : Nat) (h : off + 3 < a.size)
    (hv : v < 4294967296) :
    readLE32 (writeLE32 a off v) off = v := by
  obtain ⟨h0, h1, h2, h3⟩ := writeLE32_get a off v h
  rw [readLE32_eq_add, h0, h1, h2, h3]
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 16 = 65536 by decide,
    show (2 : Nat) ^ 24 = 16777216 by decide]
  have e1 := Nat.mod_add_div v 256
  have e2 := Nat.mod_add_div (v / 256) 256
  have e3 := Nat.mod_add_div (v / 65536) 256
  have d2 : v / 256 / 256 = v / 65536 := by
    rw [Nat.div_div_eq_div_mul, show 256 * 256 = 65536 by decide]
  have d3 : v / 65536 / 256 = v / 16777216 := by
    rw [Nat.div_div_eq_div_mul, show 65536 * 256 = 16777216 by decide]
  have hlast : v / 16777216 % 256 = v / 16777216 := by
    rw [Nat.mod_eq_of_lt]
    omega
  rw [hlast] at *
  omega


/-! ## Predictor-2 (horizontal differencing) value specification -/

/-- Running predictor-2 sum (mod 256) along one track: the original bytes at
`base + t*stride + c` for `t < n`, accumulated and masked like `go8` does. -/
def trackPrefix (orig : Array UInt8) (base stride c n : Nat) : Nat :=
  (List.range n).foldl (fun acc t => (acc + orig[base + t * stride + c]!.toNat) &&& 255) 0

theorem trackPrefix_zero (orig : Array UInt8) (base stride c : Nat) :
    trackPrefix orig base stride c 0 = 0 := rfl

theorem trackPrefix_succ (orig : Array UInt8) (base stride c n : Nat) :
    trackPrefix orig base stride c (n + 1) =
      (trackPrefix orig base stride c n + orig[base + n * stride + c]!.toNat) &&& 255 := by
  simp [trackPrefix, List.range_succ, List.foldl_append]

theorem trackPrefix_congr {a b : Array UInt8} {base stride c n : Nat}
    (h : ∀ t < n, a[base + t * stride + c]! = b[base + t * stride + c]!) :
    trackPrefix a base stride c n = trackPrefix b base stride c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trackPrefix_succ, trackPrefix_succ, ih (fun t ht => h t (by omega)), h n (by omega)]

/-- Reading back a byte written by the masked accumulation. -/
theorem uint8_ofNat_and_255_toNat (v : Nat) :
    (UInt8.ofNat (v &&& 255)).toNat = v &&& 255 := by
  rw [UInt8.toNat_ofNat', show (255 : Nat) = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- The 8-bit predictor track: after `go8` runs from `x` to `w`, every track
value is the running prefix sum and nothing outside the track moved. -/
private theorem go8_spec (w spp base c : Nat) (hspp : 0 < spp) (hc : c < spp)
    (orig : Array UInt8) (hsize : base + w * spp ≤ orig.size)
    (x prev : Nat) (buf : Array UInt8) (hxw : x ≤ w) (hbufsz : buf.size = orig.size)
    (honly : ∀ i, (∀ t < x, i ≠ base + t * spp + c) → buf[i]! = orig[i]!)
    (hdone : ∀ t < x, buf[base + t * spp + c]!.toNat = trackPrefix orig base spp c (t + 1))
    (hprev : prev = trackPrefix orig base spp c x) :
      ((∀ t < w, (unpredictH.go8 w spp base c x prev buf)[base + t * spp + c]!.toNat =
          trackPrefix orig base spp c (t + 1)) ∧
       (∀ i, (∀ t < w, i ≠ base + t * spp + c) →
          (unpredictH.go8 w spp base c x prev buf)[i]! = orig[i]!)) := by
  unfold unpredictH.go8
  split
  · rename_i hxw'
    have hszx : base + x * spp + c < buf.size := by
      have hm := Nat.mul_lt_mul_of_pos_right hxw' hspp
      have hm2 : x * spp + spp ≤ w * spp := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right spp (by omega)
      omega
    have hread : buf[base + x * spp + c]! = orig[base + x * spp + c]! :=
      honly _ (fun t ht he => by
        have hmul := Nat.mul_lt_mul_of_pos_right ht hspp
        have h2 : base + t * spp + c < base + x * spp + c := by omega
        exact absurd he (by omega))
    have hprev' : (buf[base + x * spp + c]!.toNat + prev) &&& 255 =
        trackPrefix orig base spp c (x + 1) := by
      rw [trackPrefix_succ, hread, ← hprev, Nat.add_comm]
    exact go8_spec w spp base c hspp hc orig hsize (x + 1) _ _ (by omega)
      (by rw [Array.size_set!]; exact hbufsz)
      (by
        intro i hi
        rw [Array.getElem!_set!_ne _ (base + x * spp + c) i _ (by
          intro he
          exact hi x (by omega) he.symm)]
        exact honly i (fun t ht => hi t (by omega)))
      (by
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · rw [Array.getElem!_set!_ne _ (base + x * spp + c) (base + t * spp + c) _ (by
            intro he
            have hmul := Nat.mul_lt_mul_of_pos_right ht hspp
            omega)]
          exact hdone t ht
        · rw [Array.getElem!_set!_self _ _ _ hszx, uint8_ofNat_and_255_toNat]
          exact hprev')
      (by rw [trackPrefix_succ, hread, ← hprev, Nat.add_comm])
  · rename_i hxw'
    have hx : x = w := by omega
    exact ⟨fun t ht => hdone t (by omega),
      fun i hi => honly i (fun t ht => hi t (by omega))⟩
termination_by w - x

/-- Generic parallel-track fold: if every step owns a disjoint index family
and turns the untouched track into its spec value while leaving everything
else alone, then the fold over `range n` computes every track's spec value
and only ever touches those tracks. -/
theorem foldl_tracks_spec {n m : Nat} (step : Array UInt8 → Nat → Array UInt8)
    (idx : Nat → Nat → Nat) (val : Nat → Nat → Nat) (base : Array UInt8)
    (hdisj : ∀ c c' t t', c < n → c' < n → t < m → t' < m →
      idx c t = idx c' t' → c = c')
    (hstep : ∀ c < n, ∀ buf, buf.size = base.size →
      (∀ t < m, buf[idx c t]! = base[idx c t]!) →
      ((∀ i, (∀ t < m, i ≠ idx c t) → (step buf c)[i]! = buf[i]!) ∧
       (∀ t < m, (step buf c)[idx c t]!.toNat = val c t) ∧
       (step buf c).size = buf.size)) :
    ∀ C ≤ n,
      (∀ i, (∀ c' < C, ∀ t < m, i ≠ idx c' t) →
        ((List.range C).foldl step base)[i]! = base[i]!) ∧
      (∀ c' < C, ∀ t < m, ((List.range C).foldl step base)[idx c' t]!.toNat = val c' t) ∧
      (∀ c' ≥ C, c' < n → ∀ t < m,
        ((List.range C).foldl step base)[idx c' t]! = base[idx c' t]!) ∧
      ((List.range C).foldl step base).size = base.size := by
  intro C
  induction C with
  | zero =>
    intro _
    refine ⟨fun i _ => rfl, fun c' hc' => absurd hc' (by omega), fun c' _ _ t _ => rfl, rfl⟩
  | succ C ih =>
    intro hC
    obtain ⟨honly, hdone, hrest, hsz⟩ := ih (by omega)
    have hCn : C < n := by omega
    obtain ⟨honly', hdone', hsz'⟩ := hstep C hCn _ hsz (fun t ht => hrest C (by omega) hCn t ht)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (honly' i (fun t ht => hi C (by omega) t ht)).trans
        (honly i (fun c' hc' t ht => hi c' (by omega) t ht))
    · intro c' hc' t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hc' | rfl
      · exact (congrArg UInt8.toNat (honly' _ (fun t' ht' he => by
          have := hdisj c' C t t' (by omega) (by omega) ht ht' he
          omega))).trans (hdone c' hc' t ht)
      · exact hdone' t ht
    · intro c' hc' hc'n t ht
      rw [honly' _ (fun t' ht' he => by
        have := hdisj c' C t t' hc'n (by omega) ht ht' he
        omega)]
      exact hrest c' (by omega) hc'n t ht
    · rw [hsz']
      exact hsz




theorem mul_add_mod' (a b c : Nat) : (a * b + c) % b = c % b := by
  rw [Nat.mul_comm, Nat.mul_add_mod]

theorem mul_add_div' (a b c : Nat) (h : 0 < b) : (a * b + c) / b = a + c / b := by
  rw [Nat.mul_comm, Nat.mul_add_div h]

/-- One channel of the 8-bit predictor pass. -/
def step8 (w spp base : Nat) (buf : Array UInt8) (c : Nat) : Array UInt8 :=
  unpredictH.go8 w spp base c 1 buf[base + c]!.toNat buf

theorem go8_of_le (w spp base c x prev : Nat) (buf : Array UInt8) (h : w ≤ x) :
    unpredictH.go8 w spp base c x prev buf = buf := by
  unfold unpredictH.go8
  split
  · exfalso; omega
  · rfl

theorem channelsFold_size (w spp base n : Nat) (buf : Array UInt8) :
    ((List.range n).foldl (step8 w spp base) buf).size = buf.size := by
  induction n generalizing buf with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [step8, unpredictH_go8_size, ih]

theorem channels_spec8 (w spp base : Nat) (hspp : 0 < spp) (orig : Array UInt8)
    (hsize : base + w * spp ≤ orig.size) (buf0 : Array UInt8) (hbuf0sz : buf0.size = orig.size)
    (hrest0 : ∀ c' < spp, ∀ t < w, buf0[base + t * spp + c']! = orig[base + t * spp + c']!) :
    (∀ c' < spp, ∀ t < w,
      ((List.range spp).foldl (step8 w spp base) buf0)[base + t * spp + c']!.toNat =
        trackPrefix orig base spp c' (t + 1)) ∧
    (∀ i, (∀ c' < spp, ∀ t < w, i ≠ base + t * spp + c') →
      ((List.range spp).foldl (step8 w spp base) buf0)[i]! = buf0[i]!) := by
  have hmain := foldl_tracks_spec (n := spp) (m := w) (step8 w spp base) (fun c t => base + t * spp + c)
    (fun c t => trackPrefix orig base spp c (t + 1)) buf0
    (fun c c' t t' hc hc' ht ht' he => by
      have he' : t * spp + c = t' * spp + c' := by omega
      have h1 : c = (t * spp + c) % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc]
      have h2 : c' = (t' * spp + c') % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc']
      have h3 : t * spp + c = t' * spp + c' := by omega
      rw [h3] at h1
      omega)
    (fun c hc buf hsz hagree => by
      by_cases hw : w = 0
      · subst hw
        refine ⟨?_, ?_, ?_⟩
        · intro i _
          rw [step8, go8_of_le _ _ _ _ _ _ _ (by omega)]
        · intro t ht
          exact absurd ht (by simp)
        · rw [step8, go8_of_le _ _ _ _ _ _ _ (by omega)]
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
        have hsize' : base + w * spp ≤ buf.size := by omega
        have hgo := go8_spec w spp base c hspp hc buf hsize' 1 buf[base + c]!.toNat buf
          (by omega) (by rw [hsz]) (fun i _ => rfl)
          (fun t ht => by
            have ht0 : t = 0 := by omega
            subst ht0
            rw [trackPrefix_succ, trackPrefix_zero, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
              and_255_of_lt _ (UInt8.toNat_lt _)])
          (by rw [trackPrefix_succ, trackPrefix_zero, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
            and_255_of_lt _ (UInt8.toNat_lt _)])
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          rw [step8]
          exact hgo.2 i hi
        · intro t ht
          have hc' : trackPrefix buf base spp c (t + 1) =
              trackPrefix orig base spp c (t + 1) :=
            trackPrefix_congr (fun u hu => by
              rw [hagree u (by omega), hrest0 c hc u (by omega)])
          rw [step8, hgo.1 t ht, hc']
        · rw [step8]
          exact unpredictH_go8_size w spp base c 1 buf[base + c]!.toNat buf)
    spp (by omega)
  exact ⟨hmain.2.1, hmain.1⟩


/-- The 8-bit predictor pass: channels within each row, rows in order. -/
def rowsFold8 (w h spp : Nat) (buf : Array UInt8) : Array UInt8 :=
  (List.range h).foldl (fun buf y =>
    (List.range spp).foldl (step8 w spp (y * (w * spp))) buf) buf

theorem rows_spec8 (w h spp : Nat) (hspp : 0 < spp) (hw : 0 < w) (orig : Array UInt8)
    (hbuf : w * h * spp ≤ orig.size) :
    ∀ y' < h, ∀ c' < spp, ∀ t < w,
      (rowsFold8 w h spp orig)[y' * (w * spp) + t * spp + c']!.toNat =
        trackPrefix orig (y' * (w * spp)) spp c' (t + 1) := by
  have hmain := foldl_tracks_spec (n := h) (m := w * spp)
    (fun buf y => (List.range spp).foldl (step8 w spp (y * (w * spp))) buf)
    (fun y t => y * (w * spp) + t)
    (fun y t => trackPrefix orig (y * (w * spp)) spp (t % spp) (t / spp + 1))
    orig
    (fun y y' t t' hy hy' ht ht' he => by
      have hpos : 0 < w * spp := Nat.mul_pos hw hspp
      have h1 : y = (y * (w * spp) + t) / (w * spp) := by
        rw [mul_add_div' _ _ _ hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
      have h2 : y' = (y' * (w * spp) + t') / (w * spp) := by
        rw [mul_add_div' _ _ _ hpos, Nat.div_eq_of_lt ht', Nat.add_zero]
      have h3 : (y * (w * spp) + t) / (w * spp) = (y' * (w * spp) + t') / (w * spp) := by
        rw [he]
      omega)
    (fun y hy buf hsz hagree => by
      have hrowpos : 0 < w * spp := Nat.mul_pos hw hspp
      have hsize' : y * (w * spp) + w * spp ≤ buf.size := by
        have hle : (y + 1) * (w * spp) ≤ h * (w * spp) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hle
        have heq : h * (w * spp) = w * h * spp := by
          rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_assoc]
        rw [heq] at hle
        omega
      have hch := channels_spec8 w spp (y * (w * spp)) hspp buf hsize' buf rfl
        (fun c' _ t _ => rfl)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        refine hch.2 i (fun c' hc' t ht => ?_)
        rw [Nat.add_assoc]
        exact hi (t * spp + c') (by
          have hm := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
          rw [Nat.succ_mul] at hm
          omega)
      · intro t ht
        have hmod : t % spp < spp := Nat.mod_lt _ hspp
        have hdiv : t / spp < w := by
          rw [Nat.div_lt_iff_lt_mul hspp]
          exact ht
        have hc' : trackPrefix buf (y * (w * spp)) spp (t % spp) (t / spp + 1) =
            trackPrefix orig (y * (w * spp)) spp (t % spp) (t / spp + 1) :=
          trackPrefix_congr (fun u hu => by
            have hu' : u ≤ t / spp := by omega
            have hlt : u * spp + t % spp < w * spp := by
              have h1 : u * spp ≤ (t / spp) * spp := Nat.mul_le_mul_right _ hu'
              have h2 : (t / spp) * spp ≤ t := Nat.div_mul_le_self t spp
              have h3 : t % spp + (t / spp) * spp = t := by
                rw [Nat.mul_comm]
                exact Nat.mod_add_div t spp
              omega
            rw [Nat.add_assoc]
            exact hagree (u * spp + t % spp) hlt)
        have ht_eq : t = t / spp * spp + t % spp := by
          rw [Nat.mul_comm, Nat.add_comm]
          exact (Nat.mod_add_div t spp).symm
        have htrack := hch.1 (t % spp) hmod (t / spp) hdiv
        rw [Nat.add_assoc, ← ht_eq] at htrack
        exact htrack.trans hc'
      · rw [channelsFold_size])
    h (by omega)
  intro y' hy' c' hc' t ht
  have hres := hmain.2.1 y' hy' (t * spp + c') (by
    have hm := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
    rw [Nat.succ_mul] at hm
    omega)
  rw [mul_add_mod', Nat.mod_eq_of_lt hc', mul_add_div' _ _ _ hspp,
    Nat.div_eq_of_lt hc', Nat.add_zero] at hres
  simpa [rowsFold8, Nat.add_assoc] using hres

/-- Value-level predictor-2 (8-bit): each sample is the running sum (mod 256)
of its row's original bytes along the sample axis. -/
theorem unpredictH_byte_eq (buf : Array UInt8) (w h spp : Nat) (hbuf : w * h * spp ≤ buf.size)
    (y c x : Nat) (hy : y < h) (hc : c < spp) (hx : x < w) :
    (unpredictH buf w h spp 1)[y * w * spp + x * spp + c]!.toNat =
      trackPrefix buf (y * w * spp) spp c (x + 1) := by
  by_cases hspp : spp = 0
  · omega
  have hspos : 0 < spp := by omega
  have hw : 0 < w := by omega
  by_cases hw2 : w < 2
  · have hw1 : w = 1 := by omega
    subst hw1
    have hx0 : x = 0 := by omega
    subst hx0
    unfold unpredictH
    rw [if_pos (by omega : 1 < 2), trackPrefix_succ, trackPrefix_zero, Nat.zero_add,
      and_255_of_lt _ (UInt8.toNat_lt _)]
  · have hmodel : unpredictH buf w h spp 1 = rowsFold8 w h spp buf := by
      unfold unpredictH rowsFold8
      rw [if_neg (by omega : ¬ w < 2)]
      simp only [show ((1 : Nat) == 1) = true from by decide, if_true, Nat.mul_one]
      rfl
    rw [hmodel, Nat.mul_assoc]
    exact rows_spec8 w h spp hspos hw buf hbuf y hy c hc x hx





/-! ## 16-bit predictor-2 track -/

def trackPrefix16 (orig : Array UInt8) (base spp c n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc t => (acc + readLE16 orig (base + (t * spp + c) * 2)) &&& 65535) 0

theorem trackPrefix16_zero (orig : Array UInt8) (base spp c : Nat) :
    trackPrefix16 orig base spp c 0 = 0 := rfl

theorem trackPrefix16_succ (orig : Array UInt8) (base spp c n : Nat) :
    trackPrefix16 orig base spp c (n + 1) =
      (trackPrefix16 orig base spp c n +
        readLE16 orig (base + (n * spp + c) * 2)) &&& 65535 := by
  simp [trackPrefix16, List.range_succ, List.foldl_append]

theorem trackPrefix16_congr {a b : Array UInt8} {base spp c n : Nat}
    (h : ∀ t < n, readLE16 a (base + (t * spp + c) * 2) =
      readLE16 b (base + (t * spp + c) * 2)) :
    trackPrefix16 a base spp c n = trackPrefix16 b base spp c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trackPrefix16_succ, trackPrefix16_succ, ih (fun t ht => h t (by omega)), h n (by omega)]

theorem readLE16_congr {a b : Array UInt8} {i : Nat}
    (h0 : a[i]! = b[i]!) (h1 : a[i + 1]! = b[i + 1]!) : readLE16 a i = readLE16 b i := by
  unfold readLE16
  rw [h0, h1]

theorem readLE16_set_ne (a : Array UInt8) (i j : Nat) (v : UInt8)
    (hj0 : j ≠ i) (hj1 : j + 1 ≠ i) :
    readLE16 (a.set! i v) j = readLE16 a j := by
  unfold readLE16
  rw [Array.getElem!_set!_ne _ i j _ (by omega), Array.getElem!_set!_ne _ i (j + 1) _ (by omega)]

theorem readLE16_writeLE16_ne (a : Array UInt8) (i j : Nat) (v : Nat)
    (h0 : j ≠ i) (h1 : j + 1 ≠ i) (h2 : j ≠ i + 1) (h3 : j + 1 ≠ i + 1) :
    readLE16 (writeLE16 a i v) j = readLE16 a j := by
  unfold writeLE16
  rw [readLE16_set_ne _ (i + 1) j _ h2 h3, readLE16_set_ne _ i j _ h0 h1]

/-- Element indices of distinct elements (16-bit) never share a byte. -/
theorem elemIdx2_ne {spp base c : Nat} (hspp : 0 < spp) {t x : Nat} (htx : t < x)
    {j j' : Nat} (hj : j < 2) (hj' : j' < 2) :
    base + (t * spp + c) * 2 + j ≠ base + (x * spp + c) * 2 + j' := by
  have hm : t * spp + spp ≤ x * spp := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right spp (by omega)
  intro he
  have h2 : (t * spp + c + 1) * 2 ≤ (x * spp + c) * 2 :=
    Nat.mul_le_mul_right 2 (by omega)
  rw [Nat.succ_mul] at h2
  omega



/-- Element indices of distinct elements (16-bit) never share a byte. -/
private theorem go16_spec (w spp base c : Nat) (hspp : 0 < spp) (hc : c < spp)
    (orig : Array UInt8) (hsize : base + w * spp * 2 ≤ orig.size)
    (x prev : Nat) (buf : Array UInt8) (hxw : x ≤ w) (hbufsz : buf.size = orig.size)
    (honly : ∀ i, (∀ t < x, ∀ j < 2, i ≠ base + (t * spp + c) * 2 + j) → buf[i]! = orig[i]!)
    (hdone : ∀ t < x, readLE16 buf (base + (t * spp + c) * 2) =
      trackPrefix16 orig base spp c (t + 1))
    (hprev : prev = trackPrefix16 orig base spp c x) :
      ((∀ t < w, readLE16 (unpredictH.go16 w spp base c x prev buf)
          (base + (t * spp + c) * 2) = trackPrefix16 orig base spp c (t + 1)) ∧
       (∀ i, (∀ t < w, ∀ j < 2, i ≠ base + (t * spp + c) * 2 + j) →
          (unpredictH.go16 w spp base c x prev buf)[i]! = orig[i]!)) := by
  unfold unpredictH.go16
  split
  · rename_i hxw'
    have hmul : x * spp + spp ≤ w * spp := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right spp (by omega)
    have hszx : base + (x * spp + c) * 2 + 1 < buf.size := by
      have hc2 : x * spp + c < w * spp := by omega
      have h2 : (x * spp + c) * 2 + 1 < (w * spp) * 2 := by
        have h3 : (x * spp + c + 1) * 2 ≤ (w * spp) * 2 := Nat.mul_le_mul_right 2 (by omega)
        rw [Nat.succ_mul] at h3
        omega
      omega
    have hread : readLE16 buf (base + (x * spp + c) * 2) =
        readLE16 orig (base + (x * spp + c) * 2) :=
      readLE16_congr
        (honly _ (fun t ht j hj => (elemIdx2_ne (j := j) (j' := 0) hspp ht hj (by omega)).symm))
        (honly _ (fun t ht j hj => (elemIdx2_ne (j := j) (j' := 1) hspp ht hj (by omega)).symm))
    have hv : (readLE16 buf (base + (x * spp + c) * 2) + prev) &&& 65535 < 65536 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hprev' : (readLE16 buf (base + (x * spp + c) * 2) + prev) &&& 65535 =
        trackPrefix16 orig base spp c (x + 1) := by
      rw [trackPrefix16_succ, hread, ← hprev, Nat.add_comm]
    refine go16_spec w spp base c hspp hc orig hsize (x + 1) _ _ (by omega)
      (by rw [writeLE16_size]; exact hbufsz) ?_ ?_ hprev'
    · intro i hi
      unfold writeLE16
      rw [Array.getElem!_set!_ne _ (base + (x * spp + c) * 2 + 1) i _ (by
          intro he
          exact hi x (by omega) 1 (by omega) he.symm),
        Array.getElem!_set!_ne _ (base + (x * spp + c) * 2) i _ (by
          intro he
          exact hi x (by omega) 0 (by omega) he.symm)]
      exact honly i (fun t ht j hj => hi t (by omega) j hj)
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · have h0 : base + (t * spp + c) * 2 ≠ base + (x * spp + c) * 2 :=
          elemIdx2_ne hspp ht (j := 0) (j' := 0) (by omega) (by omega)
        have h1 : base + (t * spp + c) * 2 + 1 ≠ base + (x * spp + c) * 2 :=
          elemIdx2_ne hspp ht (j := 1) (j' := 0) (by omega) (by omega)
        have h2 : base + (t * spp + c) * 2 ≠ base + (x * spp + c) * 2 + 1 :=
          elemIdx2_ne hspp ht (j := 0) (j' := 1) (by omega) (by omega)
        have h3 : base + (t * spp + c) * 2 + 1 ≠ base + (x * spp + c) * 2 + 1 :=
          elemIdx2_ne hspp ht (j := 1) (j' := 1) (by omega) (by omega)
        rw [readLE16_writeLE16_ne buf _ _ _ h0 h1 h2 h3]
        exact hdone t ht
      · rw [readLE16_writeLE16 buf _ _ hszx (by
          exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
        exact hprev'
  · rename_i hxw'
    have hx : x = w := by omega
    subst hx
    exact ⟨hdone, honly⟩
termination_by w - x



/-- Generic parallel-track fold for `k`-byte elements: `readE` reads one
element, and every step owns a disjoint family of `k`-byte spans. -/
theorem foldl_tracks_spec_k {n m k : Nat} (readE : Array UInt8 → Nat → Nat)
    (step : Array UInt8 → Nat → Array UInt8)
    (idx : Nat → Nat → Nat) (val : Nat → Nat → Nat) (base : Array UInt8)
    (hread : ∀ (a b : Array UInt8) (i : Nat),
      (∀ j < k, a[i + j]! = b[i + j]!) → readE a i = readE b i)
    (hdisj : ∀ c c' t t', c < n → c' < n → t < m → t' < m →
      idx c t = idx c' t' → c = c')
    (hne : ∀ c c' t t' j j', c < n → c' < n → t < m → t' < m → c ≠ c' → j < k → j' < k →
      idx c t + j ≠ idx c' t' + j')
    (hstep : ∀ c < n, ∀ buf, buf.size = base.size →
      (∀ t < m, readE buf (idx c t) = readE base (idx c t)) →
      ((∀ i, (∀ t < m, ∀ j < k, i ≠ idx c t + j) → (step buf c)[i]! = buf[i]!) ∧
       (∀ t < m, readE (step buf c) (idx c t) = val c t) ∧
       (step buf c).size = buf.size)) :
    ∀ C ≤ n,
      (∀ i, (∀ c' < C, ∀ t < m, ∀ j < k, i ≠ idx c' t + j) →
        ((List.range C).foldl step base)[i]! = base[i]!) ∧
      (∀ c' < C, ∀ t < m, readE ((List.range C).foldl step base) (idx c' t) = val c' t) ∧
      (∀ c' ≥ C, c' < n → ∀ t < m,
        readE ((List.range C).foldl step base) (idx c' t) = readE base (idx c' t)) ∧
      ((List.range C).foldl step base).size = base.size := by
  intro C
  induction C with
  | zero =>
    intro _
    refine ⟨fun i _ => rfl, fun c' hc' => absurd hc' (by omega), fun c' _ _ t _ => rfl, rfl⟩
  | succ C ih =>
    intro hC
    obtain ⟨honly, hdone, hrest, hsz⟩ := ih (by omega)
    have hCn : C < n := by omega
    obtain ⟨honly', hdone', hsz'⟩ := hstep C hCn _ hsz (fun t ht => hrest C (by omega) hCn t ht)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (honly' i (fun t ht j hj => hi C (by omega) t ht j hj)).trans
        (honly i (fun c' hc' t ht j hj => hi c' (by omega) t ht j hj))
    · intro c' hc' t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hc' | rfl
      · exact (hread _ _ _ (fun j hj => honly' _ (fun t' ht' j' hj' =>
          hne c' C t t' j j' (by omega) (by omega) ht ht' (by omega) hj hj'))).trans (hdone c' hc' t ht)
      · exact hdone' t ht
    · intro c' hc' hc'n t ht
      exact (hread _ _ _ (fun j hj => honly' _ (fun t' ht' j' hj' =>
        hne c' C t t' j j' (by omega) (by omega) ht ht' (by omega) hj hj'))).trans (hrest c' (by omega) hc'n t ht)
    · rw [hsz']
      exact hsz

/-- Byte-level disjointness of two 16-bit elements. -/
theorem elemDisj2 {spp base c c' t t' j j' : Nat} (hspp : 0 < spp)
    (hc : c < spp) (hc' : c' < spp) (hcc : c ≠ c') (hj : j < 2) (hj' : j' < 2) :
    base + (t * spp + c) * 2 + j ≠ base + (t' * spp + c') * 2 + j' := by
  intro he
  have hA : t * spp + c = t' * spp + c' := by omega
  have h1 : c = (t * spp + c) % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc]
  have h2 : c' = (t' * spp + c') % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc']
  have h3 : (t * spp + c) % spp = (t' * spp + c') % spp := by rw [hA]
  omega

theorem and_65535_of_lt (x : Nat) (h : x < 65536) : x &&& 65535 = x := by
  rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by simpa using h)

theorem go16_of_le (w spp base c x prev : Nat) (buf : Array UInt8) (h : w ≤ x) :
    unpredictH.go16 w spp base c x prev buf = buf := by
  unfold unpredictH.go16
  split
  · exfalso; omega
  · rfl

theorem go16_size (w spp base c x prev : Nat) (buf : Array UInt8) :
    (unpredictH.go16 w spp base c x prev buf).size = buf.size := by
  unfold unpredictH.go16
  split
  · rw [go16_size]
    simp [writeLE16_size]
  · rfl
termination_by w - x

/-- One channel of the 16-bit predictor pass. -/
def step16 (w spp base : Nat) (buf : Array UInt8) (c : Nat) : Array UInt8 :=
  unpredictH.go16 w spp base c 1 (readLE16 buf (base + c * 2)) buf

theorem channels_spec16 (w spp base : Nat) (hspp : 0 < spp) (orig : Array UInt8)
    (hsize : base + w * spp * 2 ≤ orig.size) (buf0 : Array UInt8)
    (hbuf0sz : buf0.size = orig.size)
    (hrest0 : ∀ c' < spp, ∀ t < w,
      readLE16 buf0 (base + (t * spp + c') * 2) = readLE16 orig (base + (t * spp + c') * 2)) :
    (∀ c' < spp, ∀ t < w,
      readLE16 ((List.range spp).foldl (step16 w spp base) buf0) (base + (t * spp + c') * 2) =
        trackPrefix16 orig base spp c' (t + 1)) ∧
    (∀ i, (∀ c' < spp, ∀ t < w, ∀ j < 2, i ≠ base + (t * spp + c') * 2 + j) →
      ((List.range spp).foldl (step16 w spp base) buf0)[i]! = buf0[i]!) := by
  have hmain := foldl_tracks_spec_k (n := spp) (m := w) (k := 2) readLE16
    (step16 w spp base) (fun c t => base + (t * spp + c) * 2)
    (fun c t => trackPrefix16 orig base spp c (t + 1)) buf0
    (fun a b i h => readLE16_congr (h 0 (by omega)) (h 1 (by omega)))
    (fun c c' t t' hc hc' ht ht' he => by
      have hA : t * spp + c = t' * spp + c' := by omega
      have h1 : c = (t * spp + c) % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc]
      have h2 : c' = (t' * spp + c') % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc']
      have h3 : (t * spp + c) % spp = (t' * spp + c') % spp := by rw [hA]
      omega)
    (fun c c' t t' j j' hc hc' _ _ hcc hj hj' => elemDisj2 hspp hc hc' hcc hj hj')
    (fun c hc buf hsz hagree => by
      by_cases hw : w = 0
      · subst hw
        refine ⟨?_, ?_, ?_⟩
        · intro i _
          rw [step16, go16_of_le _ _ _ _ _ _ _ (by omega)]
        · intro t ht
          exact absurd ht (by simp)
        · rw [step16, go16_of_le _ _ _ _ _ _ _ (by omega)]
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
        have hsize' : base + w * spp * 2 ≤ buf.size := by omega
        have hprev0 : readLE16 buf (base + c * 2) =
            trackPrefix16 buf base spp c 1 := by
          rw [trackPrefix16_succ, trackPrefix16_zero, Nat.zero_add, Nat.zero_mul,
            Nat.zero_add]
          exact (and_65535_of_lt _ (readLE16_lt buf _)).symm
        have hgo := go16_spec w spp base c hspp hc buf hsize' 1 (readLE16 buf (base + c * 2))
          buf (by omega) (by rw [hsz])
          (fun i _ => rfl)
          (fun t ht => by
            have ht0 : t = 0 := by omega
            subst ht0
            rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]
            exact hprev0)
          hprev0
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          exact hgo.2 i (fun t ht j hj => hi t ht j hj)
        · intro t ht
          have hcongr : trackPrefix16 buf base spp c (t + 1) =
              trackPrefix16 orig base spp c (t + 1) :=
            trackPrefix16_congr (fun u hu => by
              rw [hagree u (by omega), hrest0 c hc u (by omega)])
          exact (hgo.1 t ht).trans hcongr
        · exact go16_size w spp base c 1 _ buf)
    spp (by omega)
  exact ⟨hmain.2.1, hmain.1⟩



def rowsFold16 (w h spp : Nat) (buf : Array UInt8) : Array UInt8 :=
  (List.range h).foldl (fun buf y =>
    (List.range spp).foldl (step16 w spp (y * (w * spp) * 2)) buf) buf

theorem channelsFold16_size (w spp base n : Nat) (buf : Array UInt8) :
    ((List.range n).foldl (step16 w spp base) buf).size = buf.size := by
  induction n generalizing buf with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [step16, go16_size, ih]

theorem rows_spec16 (w h spp : Nat) (hspp : 0 < spp) (hw : 0 < w) (orig : Array UInt8)
    (hbuf : w * h * spp * 2 ≤ orig.size) :
    ∀ y' < h, ∀ c' < spp, ∀ t < w,
      readLE16 (rowsFold16 w h spp orig) ((y' * (w * spp) + t * spp + c') * 2) =
        trackPrefix16 orig (y' * (w * spp) * 2) spp c' (t + 1) := by
  have hmain := foldl_tracks_spec_k (n := h) (m := w * spp) (k := 2) readLE16
    (fun buf y => (List.range spp).foldl (step16 w spp (y * (w * spp) * 2)) buf)
    (fun y e => y * (w * spp) * 2 + e * 2)
    (fun y e => trackPrefix16 orig (y * (w * spp) * 2) spp (e % spp) (e / spp + 1))
    orig
    (fun a b i h => readLE16_congr (h 0 (by omega)) (h 1 (by omega)))
    (fun y y' t t' hy hy' ht ht' he => by
      have hpos : 0 < w * spp := Nat.mul_pos hw hspp
      have h0 : (w * spp) * 2 = w * spp * 2 := by rw [Nat.mul_assoc]
      have h1 : y = (y * (w * spp) * 2 + t * 2) / (w * spp * 2) := by
        rw [show y * (w * spp) * 2 + t * 2 = y * (w * spp * 2) + t * 2 by
            rw [Nat.mul_assoc], mul_add_div' _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have h2 : y' = (y' * (w * spp) * 2 + t' * 2) / (w * spp * 2) := by
        rw [show y' * (w * spp) * 2 + t' * 2 = y' * (w * spp * 2) + t' * 2 by
            rw [Nat.mul_assoc], mul_add_div' _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have h3 : (y * (w * spp) * 2 + t * 2) / (w * spp * 2) =
          (y' * (w * spp) * 2 + t' * 2) / (w * spp * 2) := by rw [he]
      omega)
    (fun y y' t t' j j' hy hy' ht ht' hyy hj hj' => by
      intro heq
      have hpos : 0 < w * spp * 2 := by
        have h := Nat.mul_pos hw hspp
        omega
      have h2 : y * (w * spp) * 2 + t * 2 + j = y * (w * spp * 2) + (t * 2 + j) := by
        rw [Nat.mul_assoc]; omega
      have h3 : y' * (w * spp) * 2 + t' * 2 + j' = y' * (w * spp * 2) + (t' * 2 + j') := by
        rw [Nat.mul_assoc]; omega
      rw [h2, h3] at heq
      have heq' : (w * spp * 2 * y + (t * 2 + j)) / (w * spp * 2) =
          (w * spp * 2 * y' + (t' * 2 + j')) / (w * spp * 2) := by
        rw [Nat.mul_comm (w * spp * 2) y, Nat.mul_comm (w * spp * 2) y', heq]
      have hm : t * 2 < (w * spp) * 2 := Nat.mul_lt_mul_of_pos_right ht (show 0 < 2 by omega)
      rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.add_zero] at heq'
      exact hyy heq')
    (fun y hy buf hsz hagree => by
      have hrowpos : 0 < w * spp := Nat.mul_pos hw hspp
      have hsize' : y * (w * spp) * 2 + w * spp * 2 ≤ buf.size := by
        have hle : (y + 1) * (w * spp) ≤ h * (w * spp) := Nat.mul_le_mul_right _ (by omega)
        have h1 : (y + 1) * (w * spp) * 2 ≤ h * (w * spp) * 2 := Nat.mul_le_mul_right _ hle
        have heq : h * (w * spp) * 2 = w * h * spp * 2 := by
          rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_assoc, Nat.mul_assoc]
        rw [heq] at h1
        have h2 : y * (w * spp) * 2 + w * spp * 2 = (y + 1) * (w * spp) * 2 := by
          rw [Nat.succ_mul]; omega
        rw [h2]
        omega
      have hch := channels_spec16 w spp (y * (w * spp) * 2) hspp buf hsize' buf rfl
        (fun c' _ t _ => rfl)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact hch.2 i (fun c' hc' t ht j hj => hi (t * spp + c') (by
          have hm2 := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
          rw [Nat.succ_mul] at hm2
          omega) j hj)
      · intro t ht
        have hmod : t % spp < spp := Nat.mod_lt _ hspp
        have hdiv : t / spp < w := by
          rw [Nat.div_lt_iff_lt_mul hspp]
          exact ht
        have ht_eq : t = t / spp * spp + t % spp := by
          rw [Nat.mul_comm, Nat.add_comm]
          exact (Nat.mod_add_div t spp).symm
        have htrack := hch.1 (t % spp) hmod (t / spp) hdiv
        rw [← ht_eq] at htrack
        have hcongr : trackPrefix16 buf (y * (w * spp) * 2) spp (t % spp) (t / spp + 1) =
            trackPrefix16 orig (y * (w * spp) * 2) spp (t % spp) (t / spp + 1) :=
          trackPrefix16_congr (fun u hu => by
            have hu' : u ≤ t / spp := by omega
            have hlt : u * spp + t % spp < w * spp := by
              have h1 : u * spp ≤ (t / spp) * spp := Nat.mul_le_mul_right _ hu'
              have h2 : (t / spp) * spp ≤ t := Nat.div_mul_le_self t spp
              have h3 : t % spp + (t / spp) * spp = t := by
                rw [Nat.mul_comm]
                exact Nat.mod_add_div t spp
              omega
            have he : u * spp + t % spp = (u * spp + t % spp) := rfl
            rw [show (y * (w * spp) * 2 + (u * spp + t % spp) * 2) =
              (y * (w * spp) * 2 + (u * spp + t % spp) * 2) from rfl]
            rw [hagree (u * spp + t % spp) hlt])
        exact htrack.trans hcongr
      · exact channelsFold16_size w spp (y * (w * spp) * 2) spp buf)
    h (by omega)
  intro y' hy' c' hc' t ht
  have hres := hmain.2.1 y' hy' (t * spp + c') (by
    have hm := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
    rw [Nat.succ_mul] at hm
    omega)
  rw [mul_add_mod', Nat.mod_eq_of_lt hc', mul_add_div' _ _ _ hspp,
    Nat.div_eq_of_lt hc', Nat.add_zero] at hres
  have h2 : y' * (w * spp) * 2 + (t * spp + c') * 2 =
      (y' * (w * spp) + t * spp + c') * 2 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  rw [h2] at hres
  exact hres



/-- Value-level predictor-2 (16-bit): each sample is the running sum (mod
65536) of its row's original 16-bit samples along the sample axis. -/
theorem unpredictH_16_eq (buf : Array UInt8) (w h spp : Nat)
    (hbuf : w * h * spp * 2 ≤ buf.size)
    (y c x : Nat) (hy : y < h) (hc : c < spp) (hx : x < w) :
    readLE16 (unpredictH buf w h spp 2) ((y * w * spp + x * spp + c) * 2) =
      trackPrefix16 buf (y * w * spp * 2) spp c (x + 1) := by
  by_cases hspp : spp = 0
  · omega
  have hspos : 0 < spp := by omega
  have hw : 0 < w := by omega
  by_cases hw2 : w < 2
  · have hw1 : w = 1 := by omega
    subst hw1
    have hx0 : x = 0 := by omega
    subst hx0
    unfold unpredictH
    rw [if_pos (by omega : 1 < 2)]
    simp only [Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [trackPrefix16_succ, trackPrefix16_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul]
    exact (and_65535_of_lt _ (readLE16_lt buf _)).symm
  · have hmodel : unpredictH buf w h spp 2 = rowsFold16 w h spp buf := by
      unfold unpredictH rowsFold16
      rw [if_neg (by omega : ¬ w < 2)]
      simp only [show ((2 : Nat) == 1) = false from by decide,
        show ((2 : Nat) == 2) = true from by decide,
        show ((2 : Nat) == 4) = false from by decide,
        Bool.false_eq_true, if_false, if_true]
      rfl
    rw [hmodel, Nat.mul_assoc]
    exact rows_spec16 w h spp hspos hw buf hbuf y hy c hc x hx





/-! ## 16-bit predictor-2 track -/

def trackPrefix32 (orig : Array UInt8) (base spp c n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc t => (acc + readLE32 orig (base + (t * spp + c) * 4)) &&& 4294967295) 0

theorem trackPrefix32_zero (orig : Array UInt8) (base spp c : Nat) :
    trackPrefix32 orig base spp c 0 = 0 := rfl

theorem trackPrefix32_succ (orig : Array UInt8) (base spp c n : Nat) :
    trackPrefix32 orig base spp c (n + 1) =
      (trackPrefix32 orig base spp c n +
        readLE32 orig (base + (n * spp + c) * 4)) &&& 4294967295 := by
  simp [trackPrefix32, List.range_succ, List.foldl_append]

theorem trackPrefix32_lt (orig : Array UInt8) (base spp c n : Nat) :
    trackPrefix32 orig base spp c n < 4294967296 := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [trackPrefix32_succ]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem trackPrefix32_congr {a b : Array UInt8} {base spp c n : Nat}
    (h : ∀ t < n, readLE32 a (base + (t * spp + c) * 4) =
      readLE32 b (base + (t * spp + c) * 4)) :
    trackPrefix32 a base spp c n = trackPrefix32 b base spp c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trackPrefix32_succ, trackPrefix32_succ, ih (fun t ht => h t (by omega)), h n (by omega)]

theorem readLE32_congr {a b : Array UInt8} {i : Nat}
    (h0 : a[i]! = b[i]!) (h1 : a[i + 1]! = b[i + 1]!)
    (h2 : a[i + 2]! = b[i + 2]!) (h3 : a[i + 3]! = b[i + 3]!) :
    readLE32 a i = readLE32 b i := by
  unfold readLE32
  rw [h0, h1, h2, h3]

theorem readLE32_set_ne (a : Array UInt8) (i j : Nat) (v : UInt8)
    (hj0 : j ≠ i) (hj1 : j + 1 ≠ i) (hj2 : j + 2 ≠ i) (hj3 : j + 3 ≠ i) :
    readLE32 (a.set! i v) j = readLE32 a j := by
  unfold readLE32
  rw [Array.getElem!_set!_ne _ i j _ (by omega), Array.getElem!_set!_ne _ i (j + 1) _ (by omega),
    Array.getElem!_set!_ne _ i (j + 2) _ (by omega), Array.getElem!_set!_ne _ i (j + 3) _ (by omega)]

theorem readLE32_writeLE32_ne (a : Array UInt8) (i j : Nat) (v : Nat)
    (h : ∀ jj < 4, ∀ ss < 4, j + jj ≠ i + ss) :
    readLE32 (writeLE32 a i v) j = readLE32 a j := by
  unfold writeLE32
  rw [readLE32_set_ne _ (i + 3) j _ (h 0 (by omega) 3 (by omega)) (h 1 (by omega) 3 (by omega))
      (h 2 (by omega) 3 (by omega)) (h 3 (by omega) 3 (by omega))]
  rw [readLE32_set_ne _ (i + 2) j _ (h 0 (by omega) 2 (by omega)) (h 1 (by omega) 2 (by omega))
      (h 2 (by omega) 2 (by omega)) (h 3 (by omega) 2 (by omega))]
  rw [readLE32_set_ne _ (i + 1) j _ (h 0 (by omega) 1 (by omega)) (h 1 (by omega) 1 (by omega))
      (h 2 (by omega) 1 (by omega)) (h 3 (by omega) 1 (by omega))]
  rw [readLE32_set_ne _ i j _ (h 0 (by omega) 0 (by omega)) (h 1 (by omega) 0 (by omega))
      (h 2 (by omega) 0 (by omega)) (h 3 (by omega) 0 (by omega))]

/-- Element indices of distinct elements (32-bit) never share a byte. -/
theorem elemIdx4_ne {spp base c : Nat} (hspp : 0 < spp) {t x : Nat} (htx : t < x)
    {j j' : Nat} (hj : j < 4) (hj' : j' < 4) :
    base + (t * spp + c) * 4 + j ≠ base + (x * spp + c) * 4 + j' := by
  have hm : t * spp + spp ≤ x * spp := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right spp (by omega)
  intro he
  have h2 : (t * spp + c + 1) * 4 ≤ (x * spp + c) * 4 :=
    Nat.mul_le_mul_right 4 (by omega)
  rw [Nat.succ_mul] at h2
  omega



/-- Element indices of distinct elements (32-bit) never share a byte. -/
private theorem go32_spec (w spp base c : Nat) (hspp : 0 < spp) (hc : c < spp)
    (orig : Array UInt8) (hsize : base + w * spp * 4 ≤ orig.size)
    (x prev : Nat) (buf : Array UInt8) (hxw : x ≤ w) (hbufsz : buf.size = orig.size)
    (honly : ∀ i, (∀ t < x, ∀ j < 4, i ≠ base + (t * spp + c) * 4 + j) → buf[i]! = orig[i]!)
    (hdone : ∀ t < x, readLE32 buf (base + (t * spp + c) * 4) =
      trackPrefix32 orig base spp c (t + 1))
    (hprev : prev = trackPrefix32 orig base spp c x) :
      ((∀ t < w, readLE32 (unpredictH.go32 w spp base c x prev buf)
          (base + (t * spp + c) * 4) = trackPrefix32 orig base spp c (t + 1)) ∧
       (∀ i, (∀ t < w, ∀ j < 4, i ≠ base + (t * spp + c) * 4 + j) →
          (unpredictH.go32 w spp base c x prev buf)[i]! = orig[i]!)) := by
  unfold unpredictH.go32
  split
  · rename_i hxw'
    have hmul : x * spp + spp ≤ w * spp := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right spp (by omega)
    have hszx : base + (x * spp + c) * 4 + 3 < buf.size := by
      have hc2 : x * spp + c < w * spp := by omega
      have h2 : (x * spp + c) * 4 + 3 < (w * spp) * 4 := by
        have h3 : (x * spp + c + 1) * 4 ≤ (w * spp) * 4 := Nat.mul_le_mul_right 4 (by omega)
        rw [Nat.succ_mul] at h3
        omega
      omega
    have hread : readLE32 buf (base + (x * spp + c) * 4) =
        readLE32 orig (base + (x * spp + c) * 4) :=
      readLE32_congr
        (honly _ (fun t ht j hj => (elemIdx4_ne (j := j) (j' := 0) hspp ht hj (by omega)).symm))
        (honly _ (fun t ht j hj => (elemIdx4_ne (j := j) (j' := 1) hspp ht hj (by omega)).symm))
        (honly _ (fun t ht j hj => (elemIdx4_ne (j := j) (j' := 2) hspp ht hj (by omega)).symm))
        (honly _ (fun t ht j hj => (elemIdx4_ne (j := j) (j' := 3) hspp ht hj (by omega)).symm))
    have hv : (readLE32 buf (base + (x * spp + c) * 4) + prev) &&& 4294967295 < 4294967296 :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hprev' : (readLE32 buf (base + (x * spp + c) * 4) + prev) &&& 4294967295 =
        trackPrefix32 orig base spp c (x + 1) := by
      rw [trackPrefix32_succ, hread, ← hprev, Nat.add_comm]
    refine go32_spec w spp base c hspp hc orig hsize (x + 1) _ _ (by omega)
      (by rw [writeLE32_size]; exact hbufsz) ?_ ?_ hprev'
    · intro i hi
      unfold writeLE32
      rw [Array.getElem!_set!_ne _ (base + (x * spp + c) * 4 + 3) i _ (by
          intro he
          exact hi x (by omega) 3 (by omega) he.symm),
        Array.getElem!_set!_ne _ (base + (x * spp + c) * 4 + 2) i _ (by
          intro he
          exact hi x (by omega) 2 (by omega) he.symm),
        Array.getElem!_set!_ne _ (base + (x * spp + c) * 4 + 1) i _ (by
          intro he
          exact hi x (by omega) 1 (by omega) he.symm),
        Array.getElem!_set!_ne _ (base + (x * spp + c) * 4) i _ (by
          intro he
          exact hi x (by omega) 0 (by omega) he.symm)]
      exact honly i (fun t ht j hj => hi t (by omega) j hj)
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [readLE32_writeLE32_ne buf _ _ _
          (fun jj hjj ss hss => elemIdx4_ne hspp ht hjj hss)]
        exact hdone t ht
      · rw [readLE32_writeLE32 buf _ _ hszx (by
          exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
        exact hprev'
  · rename_i hxw'
    have hx : x = w := by omega
    subst hx
    exact ⟨hdone, honly⟩
termination_by w - x



/-- Generic parallel-track fold for `k`-byte elements: `readE` reads one
element, and every step owns a disjoint family of `k`-byte spans. -/
theorem elemDisj4 {spp base c c' t t' j j' : Nat} (hspp : 0 < spp)
    (hc : c < spp) (hc' : c' < spp) (hcc : c ≠ c') (hj : j < 4) (hj' : j' < 4) :
    base + (t * spp + c) * 4 + j ≠ base + (t' * spp + c') * 4 + j' := by
  intro he
  have hA : t * spp + c = t' * spp + c' := by omega
  have h1 : c = (t * spp + c) % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc]
  have h2 : c' = (t' * spp + c') % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc']
  have h3 : (t * spp + c) % spp = (t' * spp + c') % spp := by rw [hA]
  omega

theorem and_4294967295_of_lt (x : Nat) (h : x < 4294967296) : x &&& 4294967295 = x := by
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by simpa using h)

theorem go32_of_le (w spp base c x prev : Nat) (buf : Array UInt8) (h : w ≤ x) :
    unpredictH.go32 w spp base c x prev buf = buf := by
  unfold unpredictH.go32
  split
  · exfalso; omega
  · rfl

theorem go32_size (w spp base c x prev : Nat) (buf : Array UInt8) :
    (unpredictH.go32 w spp base c x prev buf).size = buf.size := by
  unfold unpredictH.go32
  split
  · rw [go32_size]
    simp [writeLE32_size]
  · rfl
termination_by w - x

/-- One channel of the 16-bit predictor pass. -/
def step32 (w spp base : Nat) (buf : Array UInt8) (c : Nat) : Array UInt8 :=
  unpredictH.go32 w spp base c 1 (readLE32 buf (base + c * 4)) buf

theorem channels_spec32 (w spp base : Nat) (hspp : 0 < spp) (orig : Array UInt8)
    (hsize : base + w * spp * 4 ≤ orig.size) (buf0 : Array UInt8)
    (hbuf0sz : buf0.size = orig.size)
    (hrest0 : ∀ c' < spp, ∀ t < w,
      readLE32 buf0 (base + (t * spp + c') * 4) = readLE32 orig (base + (t * spp + c') * 4)) :
    (∀ c' < spp, ∀ t < w,
      readLE32 ((List.range spp).foldl (step32 w spp base) buf0) (base + (t * spp + c') * 4) =
        trackPrefix32 orig base spp c' (t + 1)) ∧
    (∀ i, (∀ c' < spp, ∀ t < w, ∀ j < 4, i ≠ base + (t * spp + c') * 4 + j) →
      ((List.range spp).foldl (step32 w spp base) buf0)[i]! = buf0[i]!) := by
  have hmain := foldl_tracks_spec_k (n := spp) (m := w) (k := 4) readLE32
    (step32 w spp base) (fun c t => base + (t * spp + c) * 4)
    (fun c t => trackPrefix32 orig base spp c (t + 1)) buf0
    (fun a b i h => readLE32_congr (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega)))
    (fun c c' t t' hc hc' ht ht' he => by
      have hA : t * spp + c = t' * spp + c' := by omega
      have h1 : c = (t * spp + c) % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc]
      have h2 : c' = (t' * spp + c') % spp := by rw [mul_add_mod', Nat.mod_eq_of_lt hc']
      have h3 : (t * spp + c) % spp = (t' * spp + c') % spp := by rw [hA]
      omega)
    (fun c c' t t' j j' hc hc' _ _ hcc hj hj' => elemDisj4 hspp hc hc' hcc hj hj')
    (fun c hc buf hsz hagree => by
      by_cases hw : w = 0
      · subst hw
        refine ⟨?_, ?_, ?_⟩
        · intro i _
          rw [step32, go32_of_le _ _ _ _ _ _ _ (by omega)]
        · intro t ht
          exact absurd ht (by simp)
        · rw [step32, go32_of_le _ _ _ _ _ _ _ (by omega)]
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
        have hsize' : base + w * spp * 4 ≤ buf.size := by omega
        have hprev0 : readLE32 buf (base + c * 4) =
            trackPrefix32 buf base spp c 1 := by
          rw [trackPrefix32_succ, trackPrefix32_zero, Nat.zero_add, Nat.zero_mul,
            Nat.zero_add]
          exact (and_4294967295_of_lt _ (readLE32_lt buf _)).symm
        have hgo := go32_spec w spp base c hspp hc buf hsize' 1 (readLE32 buf (base + c * 4))
          buf (by omega) (by rw [hsz])
          (fun i _ => rfl)
          (fun t ht => by
            have ht0 : t = 0 := by omega
            subst ht0
            rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]
            exact hprev0)
          hprev0
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          exact hgo.2 i (fun t ht j hj => hi t ht j hj)
        · intro t ht
          have hcongr : trackPrefix32 buf base spp c (t + 1) =
              trackPrefix32 orig base spp c (t + 1) :=
            trackPrefix32_congr (fun u hu => by
              rw [hagree u (by omega), hrest0 c hc u (by omega)])
          exact (hgo.1 t ht).trans hcongr
        · exact go32_size w spp base c 1 _ buf)
    spp (by omega)
  exact ⟨hmain.2.1, hmain.1⟩



def rowsFold32 (w h spp : Nat) (buf : Array UInt8) : Array UInt8 :=
  (List.range h).foldl (fun buf y =>
    (List.range spp).foldl (step32 w spp (y * (w * spp) * 4)) buf) buf

theorem channelsFold32_size (w spp base n : Nat) (buf : Array UInt8) :
    ((List.range n).foldl (step32 w spp base) buf).size = buf.size := by
  induction n generalizing buf with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [step32, go32_size, ih]

theorem rows_spec32 (w h spp : Nat) (hspp : 0 < spp) (hw : 0 < w) (orig : Array UInt8)
    (hbuf : w * h * spp * 4 ≤ orig.size) :
    ∀ y' < h, ∀ c' < spp, ∀ t < w,
      readLE32 (rowsFold32 w h spp orig) ((y' * (w * spp) + t * spp + c') * 4) =
        trackPrefix32 orig (y' * (w * spp) * 4) spp c' (t + 1) := by
  have hmain := foldl_tracks_spec_k (n := h) (m := w * spp) (k := 4) readLE32
    (fun buf y => (List.range spp).foldl (step32 w spp (y * (w * spp) * 4)) buf)
    (fun y e => y * (w * spp) * 4 + e * 4)
    (fun y e => trackPrefix32 orig (y * (w * spp) * 4) spp (e % spp) (e / spp + 1))
    orig
    (fun a b i h => readLE32_congr (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega)))
    (fun y y' t t' hy hy' ht ht' he => by
      have hpos : 0 < w * spp := Nat.mul_pos hw hspp
      have h0 : (w * spp) * 4 = w * spp * 4 := by rw [Nat.mul_assoc]
      have h1 : y = (y * (w * spp) * 4 + t * 4) / (w * spp * 4) := by
        rw [show y * (w * spp) * 4 + t * 4 = y * (w * spp * 4) + t * 4 by
            rw [Nat.mul_assoc], mul_add_div' _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have h2 : y' = (y' * (w * spp) * 4 + t' * 4) / (w * spp * 4) := by
        rw [show y' * (w * spp) * 4 + t' * 4 = y' * (w * spp * 4) + t' * 4 by
            rw [Nat.mul_assoc], mul_add_div' _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have h3 : (y * (w * spp) * 4 + t * 4) / (w * spp * 4) =
          (y' * (w * spp) * 4 + t' * 4) / (w * spp * 4) := by rw [he]
      omega)
    (fun y y' t t' j j' hy hy' ht ht' hyy hj hj' => by
      intro heq
      have hpos : 0 < w * spp * 4 := by
        have h := Nat.mul_pos hw hspp
        omega
      have h2 : y * (w * spp) * 4 + t * 4 + j = y * (w * spp * 4) + (t * 4 + j) := by
        rw [Nat.mul_assoc]; omega
      have h3 : y' * (w * spp) * 4 + t' * 4 + j' = y' * (w * spp * 4) + (t' * 4 + j') := by
        rw [Nat.mul_assoc]; omega
      rw [h2, h3] at heq
      have heq' : (w * spp * 4 * y + (t * 4 + j)) / (w * spp * 4) =
          (w * spp * 4 * y' + (t' * 4 + j')) / (w * spp * 4) := by
        rw [Nat.mul_comm (w * spp * 4) y, Nat.mul_comm (w * spp * 4) y', heq]
      have hm : t * 4 < (w * spp) * 4 := Nat.mul_lt_mul_of_pos_right ht (show 0 < 4 by omega)
      rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.add_zero] at heq'
      exact hyy heq')
    (fun y hy buf hsz hagree => by
      have hrowpos : 0 < w * spp := Nat.mul_pos hw hspp
      have hsize' : y * (w * spp) * 4 + w * spp * 4 ≤ buf.size := by
        have hle : (y + 1) * (w * spp) ≤ h * (w * spp) := Nat.mul_le_mul_right _ (by omega)
        have h1 : (y + 1) * (w * spp) * 4 ≤ h * (w * spp) * 4 := Nat.mul_le_mul_right _ hle
        have heq : h * (w * spp) * 4 = w * h * spp * 4 := by
          rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_assoc, Nat.mul_assoc]
        rw [heq] at h1
        have h2 : y * (w * spp) * 4 + w * spp * 4 = (y + 1) * (w * spp) * 4 := by
          rw [Nat.succ_mul]; omega
        rw [h2]
        omega
      have hch := channels_spec32 w spp (y * (w * spp) * 4) hspp buf hsize' buf rfl
        (fun c' _ t _ => rfl)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact hch.2 i (fun c' hc' t ht j hj => hi (t * spp + c') (by
          have hm2 := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
          rw [Nat.succ_mul] at hm2
          omega) j hj)
      · intro t ht
        have hmod : t % spp < spp := Nat.mod_lt _ hspp
        have hdiv : t / spp < w := by
          rw [Nat.div_lt_iff_lt_mul hspp]
          exact ht
        have ht_eq : t = t / spp * spp + t % spp := by
          rw [Nat.mul_comm, Nat.add_comm]
          exact (Nat.mod_add_div t spp).symm
        have htrack := hch.1 (t % spp) hmod (t / spp) hdiv
        rw [← ht_eq] at htrack
        have hcongr : trackPrefix32 buf (y * (w * spp) * 4) spp (t % spp) (t / spp + 1) =
            trackPrefix32 orig (y * (w * spp) * 4) spp (t % spp) (t / spp + 1) :=
          trackPrefix32_congr (fun u hu => by
            have hu' : u ≤ t / spp := by omega
            have hlt : u * spp + t % spp < w * spp := by
              have h1 : u * spp ≤ (t / spp) * spp := Nat.mul_le_mul_right _ hu'
              have h2 : (t / spp) * spp ≤ t := Nat.div_mul_le_self t spp
              have h3 : t % spp + (t / spp) * spp = t := by
                rw [Nat.mul_comm]
                exact Nat.mod_add_div t spp
              omega
            have he : u * spp + t % spp = (u * spp + t % spp) := rfl
            rw [show (y * (w * spp) * 4 + (u * spp + t % spp) * 4) =
              (y * (w * spp) * 4 + (u * spp + t % spp) * 4) from rfl]
            rw [hagree (u * spp + t % spp) hlt])
        exact htrack.trans hcongr
      · exact channelsFold32_size w spp (y * (w * spp) * 4) spp buf)
    h (by omega)
  intro y' hy' c' hc' t ht
  have hres := hmain.2.1 y' hy' (t * spp + c') (by
    have hm := Nat.mul_le_mul_right spp (show t + 1 ≤ w by omega)
    rw [Nat.succ_mul] at hm
    omega)
  rw [mul_add_mod', Nat.mod_eq_of_lt hc', mul_add_div' _ _ _ hspp,
    Nat.div_eq_of_lt hc', Nat.add_zero] at hres
  have h2 : y' * (w * spp) * 4 + (t * spp + c') * 4 =
      (y' * (w * spp) + t * spp + c') * 4 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  rw [h2] at hres
  exact hres



/-- Value-level predictor-2 (32-bit): each sample is the running sum (mod
4294967296) of its row's original 32-bit samples along the sample axis. -/
theorem unpredictH_32_eq (buf : Array UInt8) (w h spp : Nat)
    (hbuf : w * h * spp * 4 ≤ buf.size)
    (y c x : Nat) (hy : y < h) (hc : c < spp) (hx : x < w) :
    readLE32 (unpredictH buf w h spp 4) ((y * w * spp + x * spp + c) * 4) =
      trackPrefix32 buf (y * w * spp * 4) spp c (x + 1) := by
  by_cases hspp : spp = 0
  · omega
  have hspos : 0 < spp := by omega
  have hw : 0 < w := by omega
  by_cases hw2 : w < 2
  · have hw1 : w = 1 := by omega
    subst hw1
    have hx0 : x = 0 := by omega
    subst hx0
    unfold unpredictH
    rw [if_pos (by omega : 1 < 2)]
    simp only [Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [trackPrefix32_succ, trackPrefix32_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul]
    exact (and_4294967295_of_lt _ (readLE32_lt buf _)).symm
  · have hmodel : unpredictH buf w h spp 4 = rowsFold32 w h spp buf := by
      unfold unpredictH rowsFold32
      rw [if_neg (by omega : ¬ w < 2)]
      simp only [show ((4 : Nat) == 1) = false from by decide,
        show ((4 : Nat) == 2) = false from by decide,
        show ((4 : Nat) == 4) = true from by decide,
        Bool.false_eq_true, if_false, if_true]
      rfl
    rw [hmodel, Nat.mul_assoc]
    exact rows_spec32 w h spp hspos hw buf hbuf y hy c hc x hx





/-! ## Predictor-3 (floating point) value specification -/

/-- Strided byte prefix sum: position `base + i` accumulates every `spp`-th
byte down to the start of its row. -/
def fpPrefix (buf : Array UInt8) (spp base i : Nat) : Nat :=
  if 0 < spp ∧ spp ≤ i then
    (buf[base + i]!.toNat + fpPrefix buf spp base (i - spp)) &&& 255
  else buf[base + i]!.toNat &&& 255
termination_by i
decreasing_by omega

theorem fpPrefix_lt_base {buf : Array UInt8} {spp base i : Nat} (h : i < spp) :
    fpPrefix buf spp base i = buf[base + i]!.toNat := by
  rw [fpPrefix, if_neg (by omega), and_255_of_lt _ (u8_lt_256 _)]

theorem fpPrefix_succ {buf : Array UInt8} {spp base i : Nat} (hspp : 0 < spp) (h : spp ≤ i) :
    fpPrefix buf spp base i =
      (buf[base + i]!.toNat + fpPrefix buf spp base (i - spp)) &&& 255 := by
  rw [fpPrefix]; simp only [hspp, h, and_true, if_true]

/-- One accumulation step of the predictor-3 row pre-pass. -/
def fpAccStep (buf : Array UInt8) (spp base k : Nat) : Array UInt8 :=
  buf.set! (base + spp + k)
    (UInt8.ofNat ((buf[base + spp + k]!.toNat + buf[base + spp + k - spp]!.toNat) &&& 255))

/-- After the first `K` accumulation steps every position below `K + spp` holds
its strided prefix sum and the rest of the row is untouched. -/
theorem fpAcc_spec (buf : Array UInt8) (spp base cc : Nat) (hspp : 0 < spp)
    (hsize : base + cc ≤ buf.size) :
    ∀ K ≤ cc - spp, (∀ i < cc,
      (((List.range K).foldl (fpAccStep · spp base) buf)[base + i]!.toNat =
        if i < K + spp then fpPrefix buf spp base i else buf[base + i]!.toNat)) ∧
      ((List.range K).foldl (fpAccStep · spp base) buf).size = buf.size := by
  intro K
  induction K with
  | zero =>
    intro _
    constructor
    · intro i hi
      rw [List.range_zero, List.foldl_nil]
      by_cases h : i < 0 + spp
      · rw [if_pos h]
        exact (fpPrefix_lt_base (by omega)).symm
      · rw [if_neg h]
    · rfl
  | succ K ih =>
    intro hK
    obtain ⟨hinv, hsz⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hk : K + spp < cc := by omega
    have hkS : base + (K + spp) < buf.size := by omega
    constructor
    · intro i hi
      by_cases hki : i = K + spp
      · subst hki
        dsimp only [fpAccStep]
        rw [show base + spp + K = base + (K + spp) by omega]
        rw [Array.getElem!_set!_self _ _ _ (by rw [hsz]; exact hkS)]
        rw [UInt8.toNat_ofNat', if_pos (by omega)]
        have hA : ((List.range K).foldl (fpAccStep · spp base) buf)[base + (K + spp)]!.toNat =
            buf[base + (K + spp)]!.toNat := by
          have := hinv (K + spp) hk
          rwa [if_neg (by omega)] at this
        have hB : ((List.range K).foldl (fpAccStep · spp base) buf)[base + (K + spp) - spp]!.toNat =
            fpPrefix buf spp base K := by
          rw [show base + (K + spp) - spp = base + K by omega]
          have := hinv K (by omega)
          rwa [if_pos (by omega)] at this
        rw [hA, hB, fpPrefix_succ (i := K + spp) hspp (by omega),
          show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.add_sub_cancel]
      · dsimp only [fpAccStep]
        rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        have h2 := hinv i hi
        by_cases hlt : i < K + spp
        · rw [if_pos hlt] at h2
          rw [if_pos (by omega : i < K + 1 + spp)]
          exact h2
        · rw [if_neg hlt] at h2
          by_cases hlt2 : i < K + 1 + spp
          · exact absurd (by omega : i = K + spp) hki
          · rw [if_neg hlt2]
            exact h2
    · dsimp only [fpAccStep]
      rw [Array.size_set!]
      exact hsz



theorem fpTransInner_size (tmp : Array UInt8) (wc bytes base n : Nat) :
    ∀ (B : Nat) (buf : Array UInt8),
      ((List.range B).foldl (fun buf b => buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf).size
        = buf.size := by
  intro B
  induction B with
  | zero => intro buf; rfl
  | succ B ih =>
    intro buf
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.size_set!, ih]



theorem fpTransInner_spec (tmp : Array UInt8) (wc bytes base : Nat) (buf : Array UInt8)
    (n : Nat) (hn : n < wc) (hsize : base + wc * bytes ≤ buf.size) :
    ∀ B ≤ bytes,
      (∀ b < B,
        ((List.range B).foldl (fun buf b => buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf)[
          base + bytes * n + b]! = tmp[(bytes - 1 - b) * wc + n]!) ∧
      (∀ i, (∀ b < B, i ≠ base + bytes * n + b) →
        ((List.range B).foldl (fun buf b => buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf)[i]! =
          buf[i]!) := by
  intro B
  induction B with
  | zero =>
    intro _
    exact ⟨fun b hb => absurd hb (by omega), fun i _ => rfl⟩
  | succ B ih =>
    intro hB
    obtain ⟨hdone, honly⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · intro b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        exact hdone b hb
      · rw [Array.getElem!_set!_self _ _ _ (by
          have hbnd : base + bytes * n + b < buf.size := by
            have hm := Nat.mul_le_mul_right bytes (show n + 1 ≤ wc by omega)
            rw [Nat.succ_mul, Nat.mul_comm n bytes] at hm
            have hc : wc * bytes = bytes * wc := Nat.mul_comm _ _
            omega
          rwa [fpTransInner_size tmp wc bytes base n b buf])]
    · intro i hi
      rw [Array.getElem!_set!_ne _ _ _ _ (by
        intro he
        exact hi B (by omega) he.symm)]
      exact honly i (fun b hb => hi b (by omega))

theorem fpTranspose_spec (tmp : Array UInt8) (wc bytes base : Nat) (buf : Array UInt8)
    (hbytes : 0 < bytes) (hsize : base + wc * bytes ≤ buf.size) :
    (∀ n < wc, ∀ b < bytes,
      ((List.range wc).foldl (fun buf n =>
        (List.range bytes).foldl (fun buf b =>
          buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf) buf)[
          base + bytes * n + b]!.toNat = tmp[(bytes - 1 - b) * wc + n]!.toNat) ∧
    (∀ i, (∀ n < wc, ∀ b < bytes, i ≠ base + bytes * n + b) →
      ((List.range wc).foldl (fun buf n =>
        (List.range bytes).foldl (fun buf b =>
          buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf) buf)[i]! = buf[i]!) := by
  have hmain := foldl_tracks_spec_k (n := wc) (m := bytes) (k := 1)
    (fun a i => a[i]!.toNat)
    (fun buf n => (List.range bytes).foldl (fun buf b =>
      buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf)
    (fun n b => base + bytes * n + b) (fun n b => tmp[(bytes - 1 - b) * wc + n]!.toNat) buf
    (fun a b i h => by simpa using congrArg UInt8.toNat (h 0 (by omega)))
    (fun n n' b b' hn hn' hb hb' he => by
      have h1 : bytes * n + b = bytes * n' + b' := by omega
      have h2 : n = (bytes * n + b) / bytes := by
        rw [Nat.mul_add_div hbytes, Nat.div_eq_of_lt hb, Nat.add_zero]
      have h3 : n' = (bytes * n' + b') / bytes := by
        rw [Nat.mul_add_div hbytes, Nat.div_eq_of_lt hb', Nat.add_zero]
      rw [h1] at h2
      omega)
    (fun n n' b b' j j' hn hn' hb hb' hnn hj hj' => by
      have hj0 : j = 0 := by omega
      have hj0' : j' = 0 := by omega
      subst hj0 hj0'
      intro he
      have h1 : bytes * n + b = bytes * n' + b' := by omega
      have h2 : n = (bytes * n + b) / bytes := by
        rw [Nat.mul_add_div hbytes, Nat.div_eq_of_lt hb, Nat.add_zero]
      have h3 : n' = (bytes * n' + b') / bytes := by
        rw [Nat.mul_add_div hbytes, Nat.div_eq_of_lt hb', Nat.add_zero]
      rw [h1] at h2
      exact hnn (by omega))
    (fun n hn buf hsz hagree => by
      have hin := fpTransInner_spec tmp wc bytes base buf n hn (by omega) bytes (by omega)
      exact ⟨fun i hi => hin.2 i (fun b hb => hi b hb 0 (by omega)),
        fun b hb => congrArg UInt8.toNat (hin.1 b hb),
        fpTransInner_size tmp wc bytes base n bytes buf⟩)
    wc (by omega)
  refine ⟨?_, ?_⟩
  · intro n hn b hb
    exact hmain.2.1 n hn b hb
  · intro i hi
    exact hmain.1 i (fun n hn b hb j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact hi n hn b hb)



/-- The accumulation pre-pass never touches positions outside its row. -/
theorem fpAcc_outside (buf : Array UInt8) (spp base cc K : Nat)
    (hK : K ≤ cc - spp) :
    ∀ i, (i < base ∨ base + cc ≤ i) →
      ((List.range K).foldl (fpAccStep · spp base) buf)[i]! = buf[i]! := by
  induction K with
  | zero => intro i _; rfl
  | succ K ih =>
    intro i hi
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [fpAccStep]
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
    exact ih (by omega) i hi

/-- The predictor-3 row transform: strided accumulation, then byte-plane
transpose of the row. -/
def fpRow (w spp bytes base : Nat) (buf : Array UInt8) : Array UInt8 :=
  let wc := w * spp
  let cc := wc * bytes
  let acc := (List.range (cc - spp)).foldl (fpAccStep · spp base) buf
  let tmp := acc.extract base (base + cc)
  (List.range wc).foldl (fun buf n =>
    (List.range bytes).foldl (fun buf b =>
      buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf) acc

theorem getElem!_extract (a : Array UInt8) (start stop i : Nat) (h : i < stop - start)
    (hsz : stop ≤ a.size) :
    (a.extract start stop)[i]! = a[start + i]! := by
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  have : i < min stop a.size - start := by rw [Nat.min_eq_left hsz]; omega
  rw [if_pos this]

theorem fpTranspose_size_gen (tmp : Array UInt8) (wc bytes base : Nat) :
    ∀ (W : Nat) (buf : Array UInt8),
      ((List.range W).foldl (fun buf n =>
        (List.range bytes).foldl (fun buf b =>
          buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf) buf).size =
        buf.size := by
  intro W
  induction W with
  | zero => intro buf; rfl
  | succ W ih =>
    intro buf
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [fpTransInner_size, ih]

theorem fpTranspose_size (tmp : Array UInt8) (wc bytes base : Nat) (buf : Array UInt8) :
    ((List.range wc).foldl (fun buf n =>
      (List.range bytes).foldl (fun buf b =>
        buf.set! (base + bytes * n + b) tmp[(bytes - 1 - b) * wc + n]!) buf) buf).size =
      buf.size :=
  fpTranspose_size_gen tmp wc bytes base wc buf

theorem fpPrefix_congr {a b : Array UInt8} {spp base i : Nat}
    (h : ∀ t ≤ i, a[base + t]! = b[base + t]!) :
    fpPrefix a spp base i = fpPrefix b spp base i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold fpPrefix
    by_cases hs : 0 < spp ∧ spp ≤ i
    · rw [if_pos hs, if_pos hs, ih (i - spp) (by omega) (fun t ht => h t (by omega)),
        h i (by omega)]
    · rw [if_neg hs, if_neg hs, h i (by omega)]

theorem fpRow_spec (w spp bytes base : Nat) (hspp : 0 < spp) (hbytes : 0 < bytes)
    (hw : 0 < w)
    (buf : Array UInt8) (hsize : base + w * spp * bytes ≤ buf.size) :
    (∀ n < w * spp, ∀ b < bytes,
      (fpRow w spp bytes base buf)[base + bytes * n + b]!.toNat =
        fpPrefix buf spp base ((bytes - 1 - b) * (w * spp) + n)) ∧
    (∀ i, (i < base ∨ base + w * spp * bytes ≤ i) → (fpRow w spp bytes base buf)[i]! = buf[i]!) := by
  have hacc := fpAcc_spec buf spp base (w * spp * bytes) hspp hsize (w * spp * bytes - spp)
    (by omega)
  have haccout := fpAcc_outside buf spp base (w * spp * bytes) (w * spp * bytes - spp)
    (by omega)
  have haccsz : ((List.range (w * spp * bytes - spp)).foldl (fpAccStep · spp base) buf).size =
      buf.size := hacc.2
  have htrans := fpTranspose_spec
    (((List.range (w * spp * bytes - spp)).foldl (fpAccStep · spp base) buf).extract base
      (base + w * spp * bytes)) (w * spp) bytes base _ hbytes (by rw [haccsz]; omega)
  constructor
  · intro n hn b hb
    have hlt : (bytes - 1 - b) * (w * spp) + n < w * spp * bytes := by
      have h1 : bytes - 1 - b ≤ bytes - 1 := by omega
      have h2 := Nat.mul_le_mul_right (w * spp) h1
      have h3 : (bytes - 1) * (w * spp) + (w * spp) = bytes * (w * spp) := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have h4 : bytes * (w * spp) = w * spp * bytes := Nat.mul_comm _ _
      omega
    have hsz2 : base + w * spp * bytes ≤
        ((List.range (w * spp * bytes - spp)).foldl (fpAccStep · spp base) buf).size := by
      rw [haccsz]; exact hsize
    have h1 := htrans.1 n hn b hb
    have h2 := congrArg UInt8.toNat (getElem!_extract (a :=
        ((List.range (w * spp * bytes - spp)).foldl (fpAccStep · spp base) buf))
      base (base + w * spp * bytes) ((bytes - 1 - b) * (w * spp) + n) (by omega) hsz2)
    have h3 := hacc.1 ((bytes - 1 - b) * (w * spp) + n) hlt
    rw [show w * spp * bytes - spp + spp = w * spp * bytes by
      have h1 : spp ≤ w * spp := by
        have := Nat.mul_le_mul_right spp hw
        simpa using this
      have h2 : w * spp ≤ w * spp * bytes := by
        have := Nat.mul_le_mul_left (w * spp) hbytes
        simpa using this
      omega, if_pos hlt] at h3
    exact h1.trans (h2.trans h3)
  · intro i hi
    exact (htrans.2 i (fun n hn b hb he => by
      have hb0 : 0 ≤ bytes * n + b := Nat.zero_le _
      rcases hi with hi | hi
      · omega
      · have h1 : bytes * n + b < w * spp * bytes := by
          have h2 : bytes * n + b < (n + 1) * bytes := by
            rw [Nat.succ_mul, Nat.mul_comm bytes n]
            omega
          exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (by omega))
        have h4 : base + (bytes * n + b) < base + w * spp * bytes :=
          Nat.add_lt_add_left h1 base
        rw [he] at hi
        omega)).trans (haccout i hi)

theorem fpAccFold_size (buf : Array UInt8) (spp base K : Nat) :
    ((List.range K).foldl (fpAccStep · spp base) buf).size = buf.size := by
  induction K generalizing buf with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [fpAccStep]
    rw [Array.size_set!, ih]

theorem fpRow_size (w spp bytes base : Nat) (buf : Array UInt8) :
    (fpRow w spp bytes base buf).size = buf.size := by
  unfold fpRow
  dsimp only
  rw [fpTranspose_size, fpAccFold_size]

theorem fpRows_spec (w h spp bytes : Nat) (hspp : 0 < spp) (hbytes : 0 < bytes)
    (hw : 0 < w)
    (orig : Array UInt8) (hbuf : w * h * spp * bytes ≤ orig.size) :
    ∀ Y ≤ h,
      (∀ y' < Y, ∀ n < w * spp, ∀ b < bytes,
        ((List.range Y).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf)
          orig)[y' * (w * spp * bytes) + bytes * n + b]!.toNat =
          fpPrefix orig spp (y' * (w * spp * bytes)) ((bytes - 1 - b) * (w * spp) + n)) ∧
      (∀ i, Y * (w * spp * bytes) ≤ i →
        ((List.range Y).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf)
          orig)[i]! = orig[i]!) ∧
      ((List.range Y).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf)
          orig).size = orig.size := by
  intro Y
  induction Y with
  | zero =>
    intro _
    exact ⟨fun y' hy' => absurd hy' (by omega), fun i _ => rfl, rfl⟩
  | succ Y ih =>
    intro hY
    obtain ⟨hfin, hrest, hsz⟩ := ih (by omega)
    have hrowsz : Y * (w * spp * bytes) + w * spp * bytes ≤
        ((List.range Y).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf)
          orig).size := by
      rw [hsz]
      have hle : (Y + 1) * (w * spp * bytes) ≤ h * (w * spp * bytes) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hle
      have heq : h * (w * spp * bytes) = w * h * spp * bytes := by ac_rfl
      omega
    have hrow := fpRow_spec w spp bytes (Y * (w * spp * bytes)) hspp hbytes hw
      ((List.range Y).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf)
        orig) hrowsz
    refine ⟨?_, ?_, ?_⟩
    · intro y' hy' n hn b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy' with hy' | rfl
      · rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have hlt : bytes * n + b < w * spp * bytes := by
          have h2 : bytes * n + b < (n + 1) * bytes := by
            rw [Nat.succ_mul, Nat.mul_comm bytes n]
            omega
          exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (by omega))
        rw [hrow.2 _ (Or.inl (by
          have hm := Nat.mul_le_mul_right (w * spp * bytes) (show y' + 1 ≤ Y by omega)
          rw [Nat.succ_mul] at hm
          omega))]
        exact hfin y' hy' n hn b hb
      · rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hrow.1 n hn b hb]
        exact fpPrefix_congr (fun t ht => hrest (y' * (w * spp * bytes) + t) (by omega))
    · intro i hi
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hrow.2 i (Or.inr (by
        rw [← Nat.succ_mul]
        exact hi))]
      exact hrest i (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ Y)) hi)
    · rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [fpRow_size, hsz]

/-- Value-level predictor-3: byte `b` of element `n` of a row is the strided
prefix sum of the transposed source byte. -/
theorem unpredictFP_byte_eq (buf : Array UInt8) (w h spp bytes : Nat)
    (hbytes2 : bytes = 2 ∨ bytes = 4) (hbuf : w * h * spp * bytes ≤ buf.size)
    (y c x b : Nat) (hy : y < h) (hc : c < spp) (hx : x < w) (hb : b < bytes) :
    (unpredictFP buf w h spp bytes)[(y * w * spp + x * spp + c) * bytes + b]!.toNat =
      fpPrefix buf spp (y * (w * spp * bytes))
        ((bytes - 1 - b) * (w * spp) + x * spp + c) := by
  have hbytes : 0 < bytes := by omega
  have hspos : 0 < spp := by omega
  have hw : 0 < w := by omega
  have hmodel : unpredictFP buf w h spp bytes =
      (List.range h).foldl (fun buf y => fpRow w spp bytes (y * (w * spp * bytes)) buf) buf := by
    unfold unpredictFP fpRow
    rcases hbytes2 with h2 | h4
    · subst h2
      rw [if_neg (by decide : ¬ (((2 : Nat) != 2 && (2 : Nat) != 4) = true))]
      rfl
    · subst h4
      rw [if_neg (by decide : ¬ (((4 : Nat) != 2 && (4 : Nat) != 4) = true))]
      rfl
  rw [hmodel]
  have hrows := fpRows_spec w h spp bytes hspos hbytes hw buf hbuf h (by omega)
  have hval := hrows.1 y hy (x * spp + c) (by
    have hm := Nat.mul_le_mul_right spp (show x + 1 ≤ w by omega)
    rw [Nat.succ_mul] at hm
    omega) b hb
  have hidx : (y * w * spp + x * spp + c) * bytes + b =
      y * (w * spp * bytes) + bytes * (x * spp + c) + b := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc y w spp, Nat.mul_add,
      Nat.mul_comm bytes (x * spp), Nat.mul_comm bytes c,
      Nat.mul_assoc y (w * spp) bytes]
    omega
  rw [hidx]
  simpa only [Nat.add_assoc] using hval


end Dng
