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


end Dng
