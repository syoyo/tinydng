import Dng.Proofs.LjpegRoundTrip

/-!
# LJPEG entropy layer: reading what the encoder wrote (M3)

The decoder reads the entropy stream MSB-first through `jReadBits` and
`jHuff`.  `bitsVal d p k` is the `k`-bit MSB-first value at bit position
`p`.  These lemmas show the readers return exactly the value the stream holds
there, given the Huffman table is prefix-free at that position.
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- Bit `p` of the stream, MSB-first within each byte. -/
def bitAt (d : ByteArray) (p : Nat) : Nat :=
  (d[p / 8]!.toNat >>> (7 - p % 8)) &&& 1

/-- The `k`-bit MSB-first value at bit position `p`. -/
def bitsVal (d : ByteArray) : Nat → Nat → Nat
  | _, 0 => 0
  | p, k + 1 => bitAt d p * 2 ^ k + bitsVal d (p + 1) k

/-- Bits `[p, p + k)` lie inside the stream. -/
def BitsIn (d : ByteArray) (p k : Nat) : Prop := ∀ i, i < k → (p + i) / 8 < d.size

theorem bitsVal_succ_right (d : ByteArray) :
    ∀ k p, bitsVal d p (k + 1) = bitsVal d p k * 2 + bitAt d (p + k) := by
  intro k
  induction k with
  | zero => intro p; simp [bitsVal]
  | succ k ih =>
    intro p
    rw [bitsVal, ih (p + 1), bitsVal, Nat.pow_succ,
      show p + 1 + k = p + (k + 1) by omega]
    grind

theorem jReadBits_go_eq (d : ByteArray) :
    ∀ k p acc, BitsIn d p k →
      jReadBits.go d k p acc = some (acc * 2 ^ k + bitsVal d p k, p + k) := by
  intro k
  induction k with
  | zero => intro p acc _; simp [jReadBits.go, bitsVal]
  | succ k ih =>
    intro p acc hin
    have h0 : p / 8 < d.size := by simpa using hin 0 (by omega)
    have hin' : BitsIn d (p + 1) k := fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hin (i + 1) (by omega)
    rw [jReadBits.go, if_pos h0, ih (p + 1) _ hin']
    simp only [bitsVal, bitAt, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [Nat.pow_succ]; grind
    · omega

/-- `jReadBits` returns the value the stream holds. -/
theorem jReadBits_eq (d : ByteArray) (p k : Nat) (h : BitsIn d p k) :
    jReadBits d p k = some (bitsVal d p k, p + k) := by
  unfold jReadBits
  rw [jReadBits_go_eq d k p 0 h]
  simp

/-- Huffman table lookup of a `(length, code)` pair, as `jHuff` performs it. -/
def huffLookup (h : HCode) (l c : Nat) :=
  h.tab.toList.find? (fun e => e.1 == l && e.2.1 == c)

/-- The Huffman search loop: if no code of length `len .. L-1` matches the
stream's prefix and length `L` matches with symbol `sym`, the loop returns
`sym` and the position after the code. -/
theorem jHuff_go_eq (h : HCode) (d : ByteArray) (pos L sym : Nat) :
    ∀ fuel len code p,
      1 ≤ len → len ≤ L → L - len < fuel →
      p = pos + (len - 1) → code = bitsVal d pos (len - 1) →
      BitsIn d pos L →
      (∀ l, len ≤ l → l < L → huffLookup h l (bitsVal d pos l) = none) →
      (∃ e, huffLookup h L (bitsVal d pos L) = some e ∧ e.2.2 = sym) →
      jHuff.go h d fuel len code p = some (sym, pos + L) := by
  intro fuel
  induction fuel with
  | zero => intro len code p _ _ hf; omega
  | succ fuel ih =>
    intro len code p h1 hL hf hp hc hin hnone hhit
    have hpin : p / 8 < d.size := by
      have := hin (len - 1) (by omega); rw [hp]; exact this
    have hcode : code * 2 + ((d[p / 8]!.toNat >>> (7 - p % 8)) &&& 1) =
        bitsVal d pos len := by
      have := bitsVal_succ_right d (len - 1) pos
      rw [show len - 1 + 1 = len by omega] at this
      rw [this, hc, hp]; rfl
    have hcode2 : code * 2 + (d[p / 8]!.toNat >>> (7 - p % 8)) % 2 =
        bitsVal d pos len := by rw [← Nat.and_one_is_mod]; exact hcode
    rw [jHuff.go, if_neg (by omega)]
    simp only [Nat.and_one_is_mod, hcode2]
    by_cases hlt : len < L
    · have hn := hnone len (Nat.le_refl _) hlt
      unfold huffLookup at hn
      rw [hn]
      exact ih (len + 1) _ _ (by omega) (by omega) (by omega) (by rw [hp]; omega)
        (by simp [show len + 1 - 1 = len by omega])
        hin (fun l hl hl2 => hnone l (by omega) hl2) hhit
    · have hle : len = L := by omega
      subst hle
      obtain ⟨e, he, hs⟩ := hhit
      unfold huffLookup at he
      rw [he]
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨hs, by omega⟩

/-- The stream holds, at `pos`, a length-`L` Huffman code for `sym` that is
the first (shortest) table match there. -/
structure CodeAt (h : HCode) (d : ByteArray) (pos sym L : Nat) : Prop where
  one_le : 1 ≤ L
  le16 : L ≤ 16
  bitsIn : BitsIn d pos L
  noPrefix : ∀ l, 1 ≤ l → l < L → huffLookup h l (bitsVal d pos l) = none
  hit : ∃ e, huffLookup h L (bitsVal d pos L) = some e ∧ e.2.2 = sym

theorem jHuff_eq {h : HCode} {d : ByteArray} {pos sym L : Nat}
    (hc : CodeAt h d pos sym L) : jHuff h d pos = some (sym, pos + L) := by
  unfold jHuff
  exact jHuff_go_eq h d pos L sym 16 1 0 pos (by omega) hc.one_le
    (by have := hc.le16; omega) (by omega) (by simp [bitsVal]) hc.bitsIn
    (fun l hl hl2 => hc.noPrefix l hl hl2) hc.hit

/-- One encoded residual at `pos`: the Huffman code of its category, then its
`ssssCat r` extra bits. -/
structure ResidualAt (h : HCode) (d : ByteArray) (pos : Nat) (r : Int) (L : Nat) : Prop where
  code : CodeAt h d pos (ssssCat r) L
  bitsIn : BitsIn d (pos + L) (ssssCat r)
  bits : bitsVal d (pos + L) (ssssCat r) = ssssBits r
  lo : -32768 ≤ r
  hi : r < 32768

/-- The entropy step decodes exactly the encoded residual. -/
theorem ljpegDiff_of_residual {h : HCode} {d : ByteArray} {pos L : Nat} {r : Int}
    (hr : ResidualAt h d pos r L) :
    ljpegDiff h d pos = some (r, pos + L + ssssCat r) := by
  obtain ⟨hext, _, _⟩ := extendSign_ssss r hr.lo hr.hi
  unfold ljpegDiff
  rw [jHuff_eq hr.code]
  dsimp only
  by_cases h0 : ssssCat r = 0
  · have hr0 : r = 0 := by
      by_cases hne : r = 0
      · exact hne
      · simp [ssssCat, hne] at h0
    simp only [h0, beq_self_eq_true, if_true, Nat.add_zero]
    subst hr0
    simp [extendSign]
  · simp only [show (ssssCat r == 0) = false by simp [h0], Bool.false_eq_true, if_false]
    rw [jReadBits_eq d _ _ hr.bitsIn, hr.bits]
    simp [hext]

/-- The stream holds the encoded residuals `rs` from `p`, ending at `q`. -/
def StreamHolds (h : HCode) (d : ByteArray) : Nat → List Int → Nat → Prop
  | p, [], q => p = q
  | p, r :: rs, q => ∃ L, ResidualAt h d p r L ∧ StreamHolds h d (p + L + ssssCat r) rs q

/-- The whole entropy layer decodes exactly the encoded residual sequence. -/
theorem ljpegDiffs_of_stream (h : HCode) (d : ByteArray) :
    ∀ (rs : List Int) (l : List Nat) (p q : Nat),
      l.length = rs.length → StreamHolds h d p rs q →
      ljpegDiffs h d l p = some (rs, q) := by
  intro rs
  induction rs with
  | nil =>
    intro l p q hl hs
    cases l with
    | nil => simp [StreamHolds] at hs; subst hs; rfl
    | cons _ _ => simp at hl
  | cons r rs ih =>
    intro l p q hl hs
    cases l with
    | nil => simp at hl
    | cons a l =>
      obtain ⟨L, hres, hrest⟩ := hs
      simp only [ljpegDiffs, ljpegDiff_of_residual hres]
      rw [ih l _ q (by simpa using hl) hrest]

/-- **M3, single-component round trip.** If the entropy stream holds the
encoder's codes for the (16-bit wrapped) residuals of `orig`, the decoder's
scan loop — the very `forIn … ljpegStep` that `ljpegDecodeSingle` runs —
reconstructs `orig` exactly, from any start buffers of the right size, and
stops at the end of the encoded data. -/
theorem ljpeg_roundtrip (w : Nat) (info : JpegInfo) (tbl : HCode) (ent : ByteArray)
    (orig : Array Nat) (hw : 0 < w) (hval : ∀ i, i < orig.size → orig[i]! < 65536)
    (q : Nat)
    (hs : StreamHolds tbl ent 0
      ((List.range orig.size).map (ljpegResidual w info orig)) q)
    (smp : Array Nat) (out : Array UInt8) (hsz : smp.size = orig.size) :
    ∃ out', forIn (List.range orig.size) (smp, out, 0)
        (fun idx s => ljpegStep w info tbl ent idx s) = some (orig, out', q) := by
  rw [ljpegLoop_eq_spec, ljpegDiffs_of_stream tbl ent _ _ 0 q (by simp) hs]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
  have hz : (List.range orig.size).zip
      ((List.range orig.size).map (ljpegResidual w info orig)) =
      (List.range orig.size).map (fun i => (i, ljpegResidual w info orig i)) := by
    generalize List.range orig.size = l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hz, ljpegRecon_roundtrip w info orig hw hval (smp, out) hsz]
  exact ⟨_, rfl, rfl, trivial⟩

end Dng
