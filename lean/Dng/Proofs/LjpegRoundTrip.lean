import Dng.Proofs.LjpegSpec

/-!
# LJPEG round trip, reconstruction layer (M3)

The encoder side of lossless JPEG computes, for every sample, the residual
`orig[i] - Px(orig, i)` against the *original* samples.  The decoder's
reconstruction fold `ljpegRecon` (see `Proofs/LjpegSpec.lean`) rebuilds the
samples from those residuals.  Because the predictor at index `i` only reads
indices `< i`, the fold reproduces every 16-bit sample exactly.
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- Encoder residual of sample `i`, predicted from the original samples and
reduced into the signed 16-bit range `[-32768, 32767]` (T.81 H.1.2.1: the
difference is computed modulo 2^16). -/
def ljpegResidual (w : Nat) (info : JpegInfo) (orig : Array Nat) (i : Nat) : Int :=
  ((orig[i]! : Int) - ljpegPredictor w info orig i + 32768) % 65536 - 32768

theorem ljpegResidual_range (w : Nat) (info : JpegInfo) (orig : Array Nat) (i : Nat) :
    -32768 ≤ ljpegResidual w info orig i ∧ ljpegResidual w info orig i < 32768 := by
  unfold ljpegResidual
  omega

/-- The predictor at `idx` only reads samples below `idx` (for `w > 0`). -/
theorem ljpegPredictor_local (w : Nat) (info : JpegInfo) (s1 s2 : Array Nat)
    (idx : Nat) (hw : 0 < w) (h : ∀ j, j < idx → s1[j]! = s2[j]!) :
    ljpegPredictor w info s1 idx = ljpegPredictor w info s2 idx := by
  unfold ljpegPredictor
  by_cases hx : idx % w = 0
  · by_cases hy : idx / w = 0
    · simp [hx, hy]
    · have hge : w ≤ idx := by
        rcases Nat.lt_or_ge idx w with hl | hl
        · exact absurd (Nat.div_eq_of_lt hl) hy
        · exact hl
      simp only [hx, hy, beq_self_eq_true, beq_iff_eq, Bool.true_and, Bool.and_true,
        Bool.or_true, Bool.true_or, if_true, if_false, Bool.false_eq_true]
      rw [h (idx - w) (by omega)]
  · have hpos : 0 < idx := by
      rcases Nat.eq_zero_or_pos idx with h0 | h0
      · subst h0; simp at hx
      · exact h0
    have h1 := h (idx - 1) (by omega)
    by_cases hy : idx / w = 0
    · simp only [hx, hy, h1, beq_iff_eq, Bool.false_and, Bool.and_false, if_false,
        Bool.false_eq_true, if_true]
    · have hge : w ≤ idx := by
        rcases Nat.lt_or_ge idx w with hl | hl
        · exact absurd (Nat.div_eq_of_lt hl) hy
        · exact hl
      have hx1 : 1 ≤ idx % w := Nat.pos_of_ne_zero hx
      have hm : idx % w ≤ idx := Nat.mod_le idx w
      have h2 := h (idx - w) (by omega)
      have h3 := h (idx - w - 1) (by omega)
      simp only [hx, hy, h1, h2, h3, beq_iff_eq, Bool.false_and, Bool.and_false,
        Bool.or_false, Bool.false_or, if_false, Bool.false_eq_true]

/-- Wrapping a value already in `[0, 2^16)` is the identity. -/
theorem ljpegWrap_of_lt (v : Nat) (hv : v < 65536) : ljpegWrap (v : Int) = v := by
  unfold ljpegWrap
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- Fold invariant: processing `(k, d_k) … (k+m-1, d_{k+m-1})` from a state
that agrees with `orig` below `k` (and has `orig`'s size) yields a state that
agrees below `k + m`. -/
theorem ljpegRecon_roundtrip_go (w : Nat) (info : JpegInfo) (orig : Array Nat)
    (hw : 0 < w) (hval : ∀ i, i < orig.size → orig[i]! < 65536) :
    ∀ (m k : Nat) (s : Array Nat × Array UInt8),
      k + m ≤ orig.size → s.1.size = orig.size →
      (∀ j, j < k → s.1[j]! = orig[j]!) →
      let r := ljpegRecon w info
        ((List.range' k m).map (fun i => (i, ljpegResidual w info orig i))) s
      r.1.size = orig.size ∧ ∀ j, j < k + m → r.1[j]! = orig[j]! := by
  intro m
  induction m with
  | zero =>
    intro k s _ hsz hagree
    exact ⟨hsz, fun j hj => hagree j (by omega)⟩
  | succ m ih =>
    intro k s hle hsz hagree
    simp only [List.range'_succ, List.map_cons, ljpegRecon]
    have hpred : ljpegPredictor w info s.1 k = ljpegPredictor w info orig k :=
      ljpegPredictor_local w info s.1 orig k hw hagree
    have hk : k < orig.size := by omega
    have hsample : ljpegWrap (ljpegPredictor w info s.1 k + ljpegResidual w info orig k)
        = orig[k]! := by
      rw [hpred]
      unfold ljpegResidual ljpegWrap
      have hv := hval k hk
      have : (ljpegPredictor w info orig k + (((orig[k]! : Int) -
          ljpegPredictor w info orig k + 32768) % 65536 - 32768)) % 65536 =
          (orig[k]! : Int) := by omega
      rw [this]
      simp
    rw [show k + (m + 1) = k + 1 + m by omega]
    refine ih (k + 1) _ (by omega) ?_ ?_
    · simp only [ljpegUpd, Array.size_set!, hsz]
    · intro j hj
      simp only [ljpegUpd]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        exact hagree j hjk
      · have hjk' : j = k := by omega
        subst hjk'
        rw [Array.getElem!_set!_self _ _ _ (by omega), hsample]

/-- **M3 reconstruction round trip.** Reconstructing from the encoder's
residuals, starting from any sample buffer of the right size, reproduces
every 16-bit sample. -/
theorem ljpegRecon_roundtrip (w : Nat) (info : JpegInfo) (orig : Array Nat)
    (hw : 0 < w) (hval : ∀ i, i < orig.size → orig[i]! < 65536)
    (s : Array Nat × Array UInt8) (hsz : s.1.size = orig.size) :
    (ljpegRecon w info
      ((List.range orig.size).map (fun i => (i, ljpegResidual w info orig i))) s).1
      = orig := by
  have h := ljpegRecon_roundtrip_go w info orig hw hval orig.size 0 s (by omega) hsz
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  rw [List.range_eq_range'] 
  obtain ⟨hsize, hall⟩ := h
  apply Array.ext
  · simpa using hsize
  · intro j hj1 hj2
    have := hall j (by simpa using hj2)
    rw [getElem!_pos _ j (by simpa using hj1), getElem!_pos orig j hj2] at this
    exact this

/-! ## SSSS category coding of a residual (T.81 H.1.2.2) -/

/-- Magnitude category: 0 for 0, else the bit length of `|r|`. -/
def ssssCat (r : Int) : Nat :=
  if r = 0 then 0 else r.natAbs.log2 + 1

/-- The `ssssCat r` extra bits: `|r|` when non-negative, else the one's
complement `2^s - 1 - |r|`. -/
def ssssBits (r : Int) : Nat :=
  if 0 ≤ r then r.natAbs else 2 ^ ssssCat r - 1 - r.natAbs

/-- Core inversion with an explicit category. -/
theorem extendSign_inv_of_range (r : Int) (s : Nat) (hs : 1 ≤ s)
    (hlo : 2 ^ (s - 1) ≤ r.natAbs) (hhi : r.natAbs < 2 ^ s) :
    extendSign (if 0 ≤ r then r.natAbs else 2 ^ s - 1 - r.natAbs) s = r := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlo
  have hp : (2 : Nat) ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
  rw [hp] at hhi ⊢
  unfold extendSign
  simp only [Nat.add_one_ne_zero, beq_iff_eq, if_false, Nat.add_sub_cancel,
    Nat.shiftLeft_eq, Nat.one_mul]
  rw [hp]
  have hP : (0 : Nat) < 2 ^ t := Nat.two_pow_pos t
  generalize (2 : Nat) ^ t = P at hlo hhi hP ⊢
  by_cases hr : 0 ≤ r
  · rw [if_pos hr, if_neg (by omega)]
    omega
  · rw [if_neg hr, if_pos (by omega)]
    push_cast
    omega

/-- **Category coding inverts.** For a residual in the signed 16-bit range,
the decoder's `extendSign` recovers it from `(ssssBits r, ssssCat r)`; the
category is at most 16 and the bits fit in it. -/
theorem extendSign_ssss (r : Int) (hlo : -32768 ≤ r) (hhi : r < 32768) :
    extendSign (ssssBits r) (ssssCat r) = r ∧ ssssCat r ≤ 16 ∧
      ssssBits r < 2 ^ ssssCat r := by
  by_cases h0 : r = 0
  · subst h0; simp [ssssCat, ssssBits, extendSign]
  · have hn : r.natAbs ≠ 0 := by omega
    have hle := Nat.log2_self_le hn
    have hlt := @Nat.lt_log2_self r.natAbs
    have hcat : ssssCat r = r.natAbs.log2 + 1 := by simp [ssssCat, h0]
    have hcat16 : r.natAbs.log2 < 16 := (Nat.log2_lt hn).2 (by omega)
    refine ⟨?_, by omega, ?_⟩
    · unfold ssssBits
      rw [hcat]
      exact extendSign_inv_of_range r _ (by omega) (by simpa using hle) hlt
    · unfold ssssBits
      rw [hcat]
      have hp : (2 : Nat) ^ (r.natAbs.log2 + 1) = 2 * 2 ^ r.natAbs.log2 := by
        rw [Nat.pow_succ]; omega
      rw [hp] at hlt ⊢
      generalize (2 : Nat) ^ r.natAbs.log2 = P at hle hlt ⊢
      by_cases hr : 0 ≤ r
      · rw [if_pos hr]; omega
      · rw [if_neg hr]; omega

end Dng
