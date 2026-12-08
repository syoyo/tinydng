import Dng.Proofs.Packed

/-!
# P4.6 scratch: packed value-level unpack
-/

namespace Dng

/-! ## bytesBE algebra -/

theorem bytesBE_lt (src : ByteArray) : ∀ (k rp : Nat), bytesBE src k rp < 256 ^ k := by
  intro k
  induction k with
  | zero => intro rp; simp [bytesBE]
  | succ k ih =>
    intro rp
    rw [bytesBE, Nat.pow_succ]
    have h1 := ih rp
    have h2 : src[rp + k]!.toNat < 256 := by simpa using UInt8.toNat_lt (src[rp + k]!)
    omega

theorem bytesBE_append (src : ByteArray) : ∀ (k k' rp : Nat),
    bytesBE src (k + k') rp = bytesBE src k rp * 256 ^ k' + bytesBE src k' (rp + k) := by
  intro k k'
  induction k' with
  | zero => intro rp; simp [bytesBE]
  | succ k' ih =>
    intro rp
    rw [← Nat.add_assoc, bytesBE, ih rp, bytesBE, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [show rp + (k + k') = rp + k + k' by omega]

/-! ## Nat bit-arithmetic helpers -/

theorem pow256_eq2pow (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by
  rw [Nat.pow_mul]

/-- Extracting the bits `[m, m + b)` of `x % 2^n` equals extracting them
from `x` (with `m + b = n`). -/
theorem div_mod_bits (x n m b : Nat) (h1 : m ≤ n) (h2 : m + b = n) :
    ((x % 2 ^ n) >>> m) % 2 ^ b = (x >>> m) % 2 ^ b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h2n : 2 ^ n = 2 ^ m * 2 ^ b := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hRlt : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.two_pow_pos n)
  have hRdiv : x % 2 ^ n / 2 ^ m < 2 ^ b := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [h2n]
    exact Nat.mod_lt x (Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos b))
  have h1 : x = x % 2 ^ n + 2 ^ b * (x / 2 ^ n) * 2 ^ m := by
    have hprod : 2 ^ b * (x / 2 ^ n) * 2 ^ m = 2 ^ n * (x / 2 ^ n) := by
      rw [Nat.mul_comm (2 ^ b * (x / 2 ^ n)) (2 ^ m), ← Nat.mul_assoc, ← h2n]
    rw [hprod, Nat.add_comm (x % 2 ^ n) (2 ^ n * (x / 2 ^ n))]
    exact (Nat.div_add_mod x (2 ^ n)).symm
  have h2 : x / 2 ^ m = 2 ^ b * (x / 2 ^ n) + x % 2 ^ n / 2 ^ m := by
    have e1 : x / 2 ^ m = (2 ^ b * (x / 2 ^ n) * 2 ^ m + x % 2 ^ n) / 2 ^ m := by
      rw [Nat.add_comm (2 ^ b * (x / 2 ^ n) * 2 ^ m) (x % 2 ^ n)]
      exact congrArg (fun z => z / 2 ^ m) h1
    rw [e1, Nat.mul_comm (2 ^ b * (x / 2 ^ n)) (2 ^ m)]
    rw [Nat.mul_add_div (Nat.two_pow_pos m)]
  rw [h2, Nat.add_comm (2 ^ b * (x / 2 ^ n)) (x % 2 ^ n / 2 ^ m)]
  rw [Nat.mul_comm (2 ^ b) (x / 2 ^ n), Nat.add_mul_mod_self_right]

/-! ## packedRefill bounds -/

theorem packedRefill_stopped (src : ByteArray) (bps : Nat) :
    ∀ (f rp bb nb : Nat), nb ≥ bps → packedRefill src bps f rp bb nb = (rp, bb, nb) := by
  intro f
  induction f with
  | zero => intro rp bb nb _; simp [packedRefill]
  | succ f ih =>
    intro rp bb nb hnb
    rw [packedRefill]
    split
    · rfl
    · omega

theorem packedRefill_bounds (src : ByteArray) (bps : Nat) (h15 : bps ≤ 15) :
    ∀ (f rp bb nb : Nat), 2 ≤ f → nb < bps + 8 →
      bps ≤ (packedRefill src bps f rp bb nb).2.2 ∧
      (packedRefill src bps f rp bb nb).2.2 < bps + 8 := by
  intro f
  induction f with
  | zero => intro rp bb nb hf _; omega
  | succ f ih =>
    intro rp bb nb hf hnb
    rcases Nat.lt_or_ge nb bps with hlt | hge
    · rw [packedRefill]
      split
      · omega
      · cases f with
        | zero => omega
        | succ f' =>
          rcases Nat.lt_or_ge (nb + 8) bps with hlt8 | hge8
          · rw [packedRefill]
            split
            · omega
            · rw [packedRefill_stopped src bps f' (rp + 1 + 1)
                ((bb * 256 + src[rp]!.toNat) * 256 + src[rp + 1]!.toNat) (nb + 8 + 8)
                (by omega)]
              show bps ≤ nb + 8 + 8 ∧ nb + 8 + 8 < bps + 8
              exact ⟨by omega, by omega⟩
          · rw [packedRefill_stopped src bps (f' + 1) (rp + 1)
              (bb * 256 + src[rp]!.toNat) (nb + 8) (by omega)]
            show bps ≤ nb + 8 ∧ nb + 8 < bps + 8
            exact ⟨by omega, by omega⟩
    · rw [packedRefill_stopped src bps (f + 1) rp bb nb hge]
      show bps ≤ nb ∧ nb < bps + 8
      exact ⟨by omega, by omega⟩

theorem and_two_pow_mask (bb nb : Nat) : bb &&& ((1 <<< nb) - 1) = bb % 2 ^ nb := by
  rw [show (1 <<< nb) = 2 ^ nb from by rw [Nat.shiftLeft_eq]; omega]
  exact Nat.and_two_pow_sub_one_eq_mod bb nb

/-! ## Sample-value spec -/

/-- The `bps`-bit MSB-first sample value formed by the bits `[p, p + bps)` of
the big-endian byte run of `K` bytes starting at byte `rowSrc`.
Independent of `K` as long as `p + bps ≤ 8 * K` (`packedSample_irrel`). -/
def packedSample (src : ByteArray) (K rowSrc p bps : Nat) : Nat :=
  (bytesBE src K rowSrc >>> (8 * K - p - bps)) % 2 ^ bps

/-- Dropping a whole byte of low-order bits from a big-endian run. -/
theorem div_shift8 (A B s : Nat) (hB : B < 2 ^ 8) :
    (A * 2 ^ 8 + B) / 2 ^ (s + 8) = A / 2 ^ s := by
  have hA : A = (A / 2 ^ s) * 2 ^ s + A % 2 ^ s := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod A (2 ^ s)).symm
  have hAsplit : A * 2 ^ 8 = (A / 2 ^ s) * 2 ^ (s + 8) + A % 2 ^ s * 2 ^ 8 := by
    have h1 : A * 2 ^ 8 = (A / 2 ^ s * 2 ^ s + A % 2 ^ s) * 2 ^ 8 :=
      congrArg (fun z => z * 2 ^ 8) hA
    rw [h1, Nat.add_mul, Nat.mul_assoc (A / 2 ^ s) (2 ^ s) (2 ^ 8), ← Nat.pow_add (2) (s) (8)]
  have h2s : 0 < 2 ^ s := Nat.two_pow_pos s
  have hRlt : A % 2 ^ s < 2 ^ s := Nat.mod_lt A h2s
  have hrem : A % 2 ^ s * 2 ^ 8 + B < 2 ^ (s + 8) := by
    have h1 : A % 2 ^ s * 2 ^ 8 + B < (A % 2 ^ s + 1) * 2 ^ 8 := by
      rw [Nat.succ_mul]
      omega
    have h2 : A % 2 ^ s + 1 ≤ 2 ^ s := by omega
    calc A % 2 ^ s * 2 ^ 8 + B < (A % 2 ^ s + 1) * 2 ^ 8 := h1
      _ ≤ 2 ^ s * 2 ^ 8 := by
          rw [Nat.mul_comm (A % 2 ^ s + 1) (2 ^ 8), Nat.mul_comm (2 ^ s) (2 ^ 8)]
          exact Nat.mul_le_mul_left (2 ^ 8) h2
      _ = 2 ^ (s + 8) := by rw [← Nat.pow_add]
  rw [hAsplit, Nat.add_assoc, Nat.mul_comm (A / 2 ^ s) (2 ^ (s + 8))]
  rw [Nat.mul_add_div (Nat.two_pow_pos (s + 8)), Nat.div_eq_of_lt hrem, Nat.add_zero]

/-- `packedSample` does not depend on the covering byte count. -/
theorem packedSample_irrel (src : ByteArray) (K j rowSrc p bps : Nat)
    (hK : p + bps ≤ 8 * K) :
    packedSample src (K + j) rowSrc p bps = packedSample src K rowSrc p bps := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hshift : 8 * (K + j + 1) - p - bps = (8 * (K + j) - p - bps) + 8 := by omega
    have hbyte : src[rowSrc + (K + j)]!.toNat < 2 ^ 8 := by
      have hb : src[rowSrc + (K + j)]!.toNat < 256 :=
        UInt8.toNat_lt (src[rowSrc + (K + j)]!)
      rw [show (256 : Nat) = 2 ^ 8 from by decide] at hb
      exact hb
    rw [← Nat.add_assoc, packedSample, packedSample, bytesBE, hshift]
    rw [Nat.shiftRight_eq_div_pow,
      div_shift8 (B := src[rowSrc + (K + j)]!.toNat) (hB := hbyte),
      Nat.shiftRight_eq_div_pow]
    have ih' : bytesBE src (K + j) rowSrc >>> (8 * (K + j) - p - bps) % 2 ^ bps
        = bytesBE src K rowSrc >>> (8 * K - p - bps) % 2 ^ bps :=
      ih
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ih']

/-! ## Packed loop invariant -/

/-- Loop-state invariant of the packed sample loop after `s` samples:
the cursor `rp` has loaded `8 * (rp - rowSrc)` bits of the row's byte run,
`s * bps` of which are consumed, leaving `nb` buffered bits whose value is
the low `nb` bits of the loaded big-endian run. -/
structure PackedInv (src : ByteArray) (rowSrc s bps : Nat) (rp bb nb : Nat) : Prop where
  rp_ge : rowSrc ≤ rp
  bits_eq : 8 * (rp - rowSrc) = s * bps + nb
  buf_eq : bb = bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb

/-- The `invert1bit` transform of a packed sample value. -/
def packedVal (invert1bit : Bool) (bps v : Nat) : Nat :=
  if invert1bit && bps == 1 then (if v == 1 then 0 else 255) else v

theorem and_shift_mask (x m b : Nat) :
    (x >>> m) &&& ((1 <<< b) - 1) = (x >>> m) % 2 ^ b := by
  rw [show ((1 <<< b) - 1) = (2 ^ b - 1) from by rw [Nat.shiftLeft_eq]; omega]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem mod_add_lt (A B c : Nat) (hdiv : c ∣ A) (hlt : B < c) : (A + B) % c = B := by
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- One packed sample step preserves the loop invariant, keeps the buffered
count under `bps + 8`, and writes the `packedSample` value of sample `s`. -/
theorem packedSampleStep_inv (src : ByteArray) (bps rowOut ob rowSrc : Nat)
    (hinv : Bool) (s : Nat) (st : Array UInt8 × Nat × Nat × Nat)
    (h1 : 1 ≤ bps) (h15 : bps ≤ 15)
    (hP : PackedInv src rowSrc s bps st.2.1 st.2.2.1 st.2.2.2)
    (hnb : st.2.2.2 < bps + 8) :
    ∃ st' : Array UInt8 × Nat × Nat × Nat,
      packedSampleStep src bps rowOut ob hinv st s = st' ∧
      PackedInv src rowSrc (s + 1) bps st'.2.1 st'.2.2.1 st'.2.2.2 ∧
      st'.2.2.2 < 8 ∧
      st'.1 = if ob == 1 then
          st.1.set! (rowOut + s)
            (UInt8.ofNat (packedVal hinv bps
              (packedSample src (st'.2.1 - rowSrc) rowSrc (s * bps) bps)))
        else
          writeLE16 st.1 (rowOut + s * 2)
            (packedVal hinv bps
              (packedSample src (st'.2.1 - rowSrc) rowSrc (s * bps) bps)) := by
  rcases st with ⟨out, rp, bb, nb⟩
  dsimp only at hP hnb ⊢
  obtain ⟨hP1, hP2, hP3⟩ := hP
  obtain ⟨r1, r2⟩ := packedRefill_bounds src bps h15 4 rp bb nb (by omega) hnb
  obtain ⟨r3, r4⟩ := packedRefill_spec src bps 4 rp bb nb
  obtain ⟨rp', bb', nb', hR⟩ :
      ∃ a b c, packedRefill src bps 4 rp bb nb = (a, b, c) := ⟨_, _, _, rfl⟩
  rw [hR] at r1 r2 r3 r4
  dsimp only at r1 r2 r3 r4
  have hrpge : rp ≤ (packedRefill src bps 4 rp bb nb).1 :=
    packedRefill_rp_ge src bps 4 rp bb nb
  rw [hR] at hrpge
  dsimp only at hrpge
  rw [pow256_eq2pow] at r4
  have hKrow : rowSrc + (rp - rowSrc) = rp := Nat.add_sub_cancel' hP1
  have hTsplit : bytesBE src (rp - rowSrc) rowSrc
      = (bytesBE src (rp - rowSrc) rowSrc / 2 ^ nb) * 2 ^ nb
        + bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hTapp : bytesBE src (rp' - rowSrc) rowSrc
      = bytesBE src (rp - rowSrc) rowSrc * 2 ^ (8 * (rp' - rp))
        + bytesBE src (rp' - rp) rp := by
    rw [show (rp' - rowSrc) = (rp - rowSrc) + (rp' - rp) from by omega, bytesBE_append, hKrow,
      pow256_eq2pow]
  have hTm : bytesBE src (rp - rowSrc) rowSrc * 2 ^ (8 * (rp' - rp))
      = (bytesBE src (rp - rowSrc) rowSrc / 2 ^ nb) * 2 ^ (nb + 8 * (rp' - rp))
        + bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp)) := by
    have h1 := congrArg (fun z => z * 2 ^ (8 * (rp' - rp))) hTsplit
    rw [Nat.add_mul, Nat.mul_assoc (bytesBE src (rp - rowSrc) rowSrc / 2 ^ nb) (2 ^ nb)
      (2 ^ (8 * (rp' - rp))), ← Nat.pow_add] at h1
    exact h1
  have hrem : bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
      + bytesBE src (rp' - rp) rp < 2 ^ (nb + 8 * (rp' - rp)) := by
    have hRm : bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb < 2 ^ nb :=
      Nat.mod_lt _ (Nat.two_pow_pos nb)
    have hB : bytesBE src (rp' - rp) rp < 2 ^ (8 * (rp' - rp)) := by
      have := bytesBE_lt src (rp' - rp) rp
      rwa [pow256_eq2pow] at this
    have hexp : (bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb + 1) * 2 ^ (8 * (rp' - rp))
        = bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
          + 2 ^ (8 * (rp' - rp)) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hstep : bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
        + bytesBE src (rp' - rp) rp
      < bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
        + 2 ^ (8 * (rp' - rp)) :=
      Nat.add_lt_add_left hB (bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb
        * 2 ^ (8 * (rp' - rp)))
    have hle : bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb + 1 ≤ 2 ^ nb :=
      Nat.succ_le_of_lt hRm
    calc bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
        + bytesBE src (rp' - rp) rp
        < (bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb + 1) * 2 ^ (8 * (rp' - rp)) := by
          rw [hexp]; exact hstep
      _ ≤ 2 ^ nb * 2 ^ (8 * (rp' - rp)) := by
          rw [Nat.mul_comm (bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb + 1) (2 ^ (8 * (rp' - rp))),
            Nat.mul_comm (2 ^ nb) (2 ^ (8 * (rp' - rp)))]
          exact Nat.mul_le_mul_left (2 ^ (8 * (rp' - rp))) hle
      _ = 2 ^ (nb + 8 * (rp' - rp)) := by rw [← Nat.pow_add]
  have hmod : bytesBE src (rp' - rowSrc) rowSrc % 2 ^ (nb + 8 * (rp' - rp))
      = bytesBE src (rp - rowSrc) rowSrc % 2 ^ nb * 2 ^ (8 * (rp' - rp))
        + bytesBE src (rp' - rp) rp := by
    rw [hTapp, hTm, Nat.add_assoc]
    exact mod_add_lt _ _ _
      (Nat.dvd_mul_left (2 ^ (nb + 8 * (rp' - rp)))
        (bytesBE src (rp - rowSrc) rowSrc / 2 ^ nb)) hrem
  rw [← r3] at hmod
  refine Exists.intro (packedSampleStep src bps rowOut ob hinv (out, rp, bb, nb) s) ?_
  refine And.intro rfl (And.intro (PackedInv.mk ?_ ?_ ?_) (And.intro ?_ ?_))
  · simp only [packedSampleStep]; rw [hR]; dsimp only
    exact Nat.le_trans hP1 hrpge
  · simp only [packedSampleStep]; rw [hR]; dsimp only
    have e1 : 8 * (rp' - rowSrc) = s * bps + nb' := by omega
    rw [e1]
    have h2 : (s + 1) * bps + (nb' - bps) = s * bps + nb' := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_sub_cancel' r1]
    rw [h2]
  · simp only [packedSampleStep]; rw [hR]; dsimp only
    rw [show (bb' &&& ((1 <<< (nb' - bps)) - 1)) = bb' % 2 ^ (nb' - bps) from
      and_two_pow_mask bb' (nb' - bps), r4, hP3, ← hmod]
    rw [Nat.mod_mod_of_dvd (bytesBE src (rp' - rowSrc) rowSrc)
      (Nat.pow_dvd_pow 2 (by omega))]
  · simp only [packedSampleStep]; rw [hR]; dsimp only
    have e1 : 8 * (rp' - rowSrc) = s * bps + nb' := by omega
    omega
  · simp only [packedSampleStep]; rw [hR]; dsimp only
    have hv : (bb' >>> (nb' - bps)) &&& ((1 <<< bps) - 1)
        = packedSample src (rp' - rowSrc) rowSrc (s * bps) bps := by
      have e1 : 8 * (rp' - rowSrc) = s * bps + nb' := by omega
      rw [packedSample, and_shift_mask, r4, hP3, ← hmod]
      rw [div_mod_bits (bytesBE src (rp' - rowSrc) rowSrc) nb' (nb' - bps) bps (by omega)
        (by omega)]
      congr 2
      omega
    rw [hv]
    split <;> rfl
/-! ## Packed row fold -/

theorem ceilDiv8_ge (a : Nat) : a ≤ 8 * ceilDiv a 8 := by
  unfold ceilDiv
  have hdm : a = 8 * (a / 8) + a % 8 :=
    (Nat.div_add_mod a 8).symm
  have hm : a % 8 < 8 := Nat.mod_lt a (by omega)
  split
  · case isTrue h =>
      rw [Nat.mul_add, Nat.mul_zero, Nat.add_zero]
      have h0 : a % 8 = 0 := by simpa using h
      omega
  · case isFalse h =>
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem packedRowBytes_ge (w spp bps : Nat) :
    w * spp * bps ≤ 8 * packedRowBytes w spp bps :=
  ceilDiv8_ge _

/-- The packed sample loop over one row preserves the invariant, keeps the
buffered count under `bps + 8`, never loads past the `K` covering bytes, and
writes exactly the `packedSample` value of each sample. -/
theorem packed_row_fold (src : ByteArray) (bps rowOut ob rowSrc K : Nat) (hinv : Bool)
    (h1 : 1 ≤ bps) (h15 : bps ≤ 15)
    (start : Array UInt8 × Nat × Nat × Nat)
    (hP0 : PackedInv src rowSrc 0 bps start.2.1 start.2.2.1 start.2.2.2)
    (hnb0 : start.2.2.2 < bps + 8)
    (hle0 : start.2.1 - rowSrc ≤ K) :
    ∀ (n : Nat), (∀ i, i < n → i * bps + bps ≤ 8 * K) →
    PackedInv src rowSrc n bps
        (packedRowFold src bps rowOut ob hinv start n).2.1
        (packedRowFold src bps rowOut ob hinv start n).2.2.1
        (packedRowFold src bps rowOut ob hinv start n).2.2.2 ∧
    (packedRowFold src bps rowOut ob hinv start n).2.2.2 < bps + 8 ∧
    (packedRowFold src bps rowOut ob hinv start n).2.1 - rowSrc ≤ K ∧
    (packedRowFold src bps rowOut ob hinv start n).1 =
      (List.range n).foldl
        (fun out i => if ob == 1 then
            out.set! (rowOut + i) (UInt8.ofNat (packedVal hinv bps
              (packedSample src K rowSrc (i * bps) bps)))
          else
            writeLE16 out (rowOut + i * 2) (packedVal hinv bps
              (packedSample src K rowSrc (i * bps) bps)))
        start.1 := by
  intro n
  induction n with
  | zero =>
    intro hK
    simp only [packedRowFold, List.range_zero, List.foldl_nil]
    refine ⟨?_, ?_, ?_, trivial⟩
    · exact hP0
    · exact hnb0
    · exact hle0
  | succ n ih =>
    intro hK
    have hsplit : packedRowFold src bps rowOut ob hinv start (n + 1) =
        packedSampleStep src bps rowOut ob hinv (packedRowFold src bps rowOut ob hinv start n) n := by
      simp only [packedRowFold, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [hsplit]
    obtain ⟨hPn, hnbn, hKn, houtn⟩ := ih (fun i hi => hK i (by omega))
    obtain ⟨st', hSeq, hInv', hBnd', hWrite⟩ :=
      packedSampleStep_inv src bps rowOut ob rowSrc hinv n
        (packedRowFold src bps rowOut ob hinv start n) h1 h15 hPn hnbn
    rw [hSeq]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← houtn]
    have hKp2 : (n + 1) * bps ≤ 8 * K := by
      rw [Nat.add_mul, Nat.one_mul]
      exact hK n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hInv'
    · omega
    · obtain hInvb := hInv'.bits_eq
      have hK8 : 8 * (st'.2.1 - rowSrc) < 8 * (K + 1) := by omega
      have hlt : st'.2.1 - rowSrc < K + 1 := Nat.lt_of_mul_lt_mul_left hK8
      omega
    · obtain hInvb := hInv'.bits_eq
      have hKp1 : n * bps + bps = (n + 1) * bps := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← packedSample_irrel src (st'.2.1 - rowSrc) (K - (st'.2.1 - rowSrc)) rowSrc
        (n * bps) bps (by omega)] at hWrite
      rw [show (st'.2.1 - rowSrc) + (K - (st'.2.1 - rowSrc)) = K from by omega] at hWrite
      exact hWrite

/-! ## Value-level packed unpack -/

/-- One-row value-level packed unpack: each sample is the MSB-first
`bps`-bit value of the bits `[i * bps, (i + 1) * bps)` of the row's
big-endian byte run, optionally inverted for 1-bit samples. -/
theorem unpackBlock_packed_one_row (src : ByteArray) (bw spp bps : Nat) (hinv : Bool)
    (hbps1 : 1 ≤ bps) (hbps15 : bps ≤ 15) (hbps8 : bps ≠ 8)
    (hsrc : packedRowBytes bw spp bps ≤ src.size) :
    unpackBlock src bw 1 spp bps false hinv =
      (List.range (bw * spp)).foldl
        (fun out i => if outBytesFor bps == 1 then
            out.set! i (UInt8.ofNat (packedVal hinv bps
              (packedSample src (packedRowBytes bw spp bps) 0 (i * bps) bps)))
          else
            writeLE16 out (i * 2) (packedVal hinv bps
              (packedSample src (packedRowBytes bw spp bps) 0 (i * bps) bps)))
        (Array.replicate (bw * spp * outBytesFor bps) 0) := by
  unfold unpackBlock
  dsimp only
  have hcond : ¬((bps == 8 || bps == 16 || bps == 32) = true) := by
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    omega
  simp only [beq_iff_eq]
  simp only [if_neg (show ¬(bps = 8) from hbps8),
    if_neg (show ¬(bps = 16) from by omega),
    if_neg (show ¬(bps = 32) from by omega),
    if_neg hcond,
    show List.range 1 = [0] from by rfl,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.mul_one]
  have hK : ∀ i, i < bw * spp → i * bps + bps ≤ 8 * packedRowBytes bw spp bps := by
    intro i hi
    have h1 : (i + 1) * bps ≤ bw * spp * bps :=
      Nat.mul_le_mul_right bps (by omega)
    have h2 : i * bps + bps = (i + 1) * bps := by
      rw [Nat.add_mul, Nat.one_mul]
    have hp := packedRowBytes_ge bw spp bps
    omega
  have hD : (packedRowFold src bps 0 (outBytesFor bps) hinv
      (Array.replicate (bw * spp * outBytesFor bps) 0, 0, 0, 0) (bw * spp)).1 =
    (List.range (bw * spp)).foldl
      (fun out i => if outBytesFor bps == 1 then
          out.set! (0 + i) (UInt8.ofNat (packedVal hinv bps
            (packedSample src (packedRowBytes bw spp bps) 0 (i * bps) bps)))
        else
          writeLE16 out (0 + i * 2) (packedVal hinv bps
            (packedSample src (packedRowBytes bw spp bps) 0 (i * bps) bps)))
      (Array.replicate (bw * spp * outBytesFor bps) 0) := by
    refine (packed_row_fold src bps 0 (outBytesFor bps) 0 (packedRowBytes bw spp bps) hinv
      hbps1 hbps15 _ (PackedInv.mk (by (dsimp only; omega)) (by (dsimp only; omega))
      (by (dsimp only; simp [bytesBE]))) (by (dsimp only; omega))
      (by (dsimp only; omega)) (bw * spp) hK).2.2.2
  simp only [beq_iff_eq] at hD
  simp only [Nat.zero_add] at hD
  exact hD

end Dng
