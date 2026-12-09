import Dng.Basic
import Dng.Codec.Sof11

/-!
# SOF11 arithmetic-coder decision kernel

A small, total range-decoder kernel used by the SOF11 formalization: the
state carries the current `range` and `code`; a probability `p` splits the
range and selects one bit.  This models the arithmetic entropy decisions
without committing to a particular renormalisation schedule.
-/

namespace Dng

structure ArithState where
  range : Nat := 4096
  code : Nat := 0
  deriving Inhabited, Repr

/-- One binary arithmetic decision.  `p` is out of 4096. -/
def arithBit (p : Nat) (st : ArithState) : Option (Bool × ArithState) :=
  if st.range == 0 || 4096 < p then none
  else
    let split := st.range * p / 4096
    if st.code < split then
      some (false, { range := split, code := st.code })
    else
      some (true, { range := st.range - split, code := st.code - split })

/-- Decode a list of binary arithmetic decisions. -/
def arithBits : List Nat → ArithState → Option (List Bool × ArithState)
  | [], st => some ([], st)
  | p :: ps, st =>
    match arithBit p st with
    | none => none
    | some (b, st') =>
      match arithBits ps st' with
      | none => none
      | some (bs, st'') => some (b :: bs, st'')



/-- A single arithmetic decision never increases the current range. -/
theorem arithBit_range_le (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) :
    st'.range ≤ st.range := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hguard
    obtain ⟨_hrange, hp⟩ := hguard
    split at h
    · cases h
      have hp' : p ≤ 4096 := by
        have h : ¬ 4096 < p := by simpa using hp
        exact Nat.le_of_not_lt h
      calc
        st.range * p / 4096 ≤ st.range * 4096 / 4096 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hp')
        _ = st.range := by simp
    · cases h
      exact Nat.sub_le _ _

/-- A successful arithmetic decision leaves a positive range when the code
was inside the range. -/
theorem arithBit_range_pos (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) (hcode : st.code < st.range) :
    0 < st'.range := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    split at h
    · rename_i hlt
      cases h
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    · rename_i hnlt
      cases h
      exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hnlt) hcode)

/-- A successful arithmetic decision keeps the code inside the current range. -/
theorem arithBit_code_lt_range (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) (hcode : st.code < st.range) :
    st'.code < st'.range := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    split at h
    · rename_i hlt
      cases h
      exact hlt
    · rename_i hnlt
      cases h
      exact Nat.sub_lt_sub_right (by omega) hcode



/-- A decoded arithmetic bit stream has exactly one bit per probability. -/
theorem arithBits_length (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') → bs.length = ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithBits] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih st1 bs1 st2 hr]

/-- Decoding a probability list never increases the range. -/
theorem arithBits_range_le (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') → st'.range ≤ st.range := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.le_refl _
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.le_trans (ih st1 bs1 st2 hr) (arithBit_range_le p st b st1 hb)

/-- Decoding a probability list keeps the range positive while the code stays
inside it. -/
theorem arithBits_range_pos (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') → 0 < st.range → st.code < st.range →
      0 < st'.range := by
  induction ps with
  | nil =>
    intro st bs st' h hpos hcode
    simp [arithBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact hpos
  | cons p ps ih =>
    intro st bs st' h hpos hcode
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih st1 bs1 st2 hr (arithBit_range_pos p st b st1 hb hcode)
          (arithBit_code_lt_range p st b st1 hb hcode)

/-- Decoding a probability list preserves the code-inside-range invariant. -/
theorem arithBits_code_lt_range (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') → st.code < st.range →
      st'.code < st'.range := by
  induction ps with
  | nil =>
    intro st bs st' h hcode
    simp [arithBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact hcode
  | cons p ps ih =>
    intro st bs st' h hcode
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih st1 bs1 st2 hr (arithBit_code_lt_range p st b st1 hb hcode)



/-- Map arithmetic bits to signed differential symbols. -/
def bitsToDiffs (bs : List Bool) : Array Int :=
  bs.toArray.map (fun b => if b then 1 else -1)

@[simp] theorem bitsToDiffs_size (bs : List Bool) :
    (bitsToDiffs bs).size = bs.length := by
  simp [bitsToDiffs]

/-- End-to-end SOF11 arithmetic path: probability stream -> bits ->
differentials -> predictor/scan -> little-endian pixel bytes. -/
def sof11DecodeBytes (w : Nat) (ps : List Nat) (st : ArithState) :
    Option (Array UInt8 × ArithState) := do
  let (bs, st') ← arithBits ps st
  pure (sof11ScanBytes w (bitsToDiffs bs), st')

theorem sof11DecodeBytes_size (w : Nat) (ps : List Nat) (st : ArithState)
    {out : Array UInt8} {st' : ArithState}
    (h : sof11DecodeBytes w ps st = some (out, st')) :
    out.size = 2 * ps.length := by
  unfold sof11DecodeBytes at h
  cases hb : arithBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    rw [sof11ScanBytes_size, bitsToDiffs_size,
      arithBits_length ps st bs st1 hb]



/-- End-to-end SOF11 byte path: the output is the scan bytes of the decoded
bit stream, and every 16-bit sample is recoverable from its little-endian
byte pair. -/
theorem sof11DecodeBytes_pair_toNat (w : Nat) (ps : List Nat) (st : ArithState)
    {out : Array UInt8} {st' : ArithState}
    (h : sof11DecodeBytes w ps st = some (out, st')) :
    ∃ (bs : List Bool) (st1 : ArithState),
      arithBits ps st = some (bs, st1) ∧ st' = st1 ∧
      out = sof11ScanBytes w (bitsToDiffs bs) ∧
      ∀ (i : Nat) (hi : i < bs.length),
        ((out.toList[2 * i]!).toNat + (out.toList[2 * i + 1]!).toNat * 256) =
          (sof11Scan w (bitsToDiffs bs))[i]'(by rw [sof11Scan_size, bitsToDiffs_size]; exact hi) := by
  unfold sof11DecodeBytes at h
  cases hb : arithBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨bs, st1, rfl, rfl, rfl, fun i hi => ?_⟩
    exact sof11ScanBytes_pair_toNat w (bitsToDiffs bs)
      (by rw [sof11Scan_size, bitsToDiffs_size]; exact hi)


/-- A decision strictly decreases the range when the probability is strictly
between 0 and 4096 and the range is already at least 4096. -/
theorem arithBit_range_lt (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) (hp0 : 0 < p) (hp : p < 4096)
    (hrange : 4096 ≤ st.range) : st'.range < st.range := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    have hsplit_lt : st.range * p / 4096 < st.range := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)]
      exact Nat.mul_lt_mul_of_pos_left hp (by omega)
    have hsplit_pos : 0 < st.range * p / 4096 := by
      apply Nat.div_pos
      · have := Nat.mul_le_mul hrange hp0
        simpa using this
      · decide
    split at h
    · rename_i hlt
      cases h
      exact hsplit_lt
    · rename_i hnlt
      cases h
      show st.range - st.range * p / 4096 < st.range
      omega

/-- The range after a decision is exactly one of the two split pieces. -/
theorem arithBit_range_cases (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) :
    st'.range = st.range * p / 4096 ∨ st'.range = st.range - st.range * p / 4096 := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · cases h
      exact Or.inl rfl
    · cases h
      exact Or.inr rfl

/-- The code after a decision is either unchanged or reduced by the split. -/
theorem arithBit_code_cases (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) :
    st'.code = st.code ∨ st'.code = st.code - st.range * p / 4096 := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · cases h
      exact Or.inl rfl
    · cases h
      exact Or.inr rfl

/-- Decoding never increases the code. -/
theorem arithBits_code_le (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') → st'.code ≤ st.code := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.le_refl _
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have h1 : st1.code ≤ st.code := by
        rcases arithBit_code_cases p st b st1 hb with hc | hc <;> rw [hc] <;> omega
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.le_trans (ih st1 bs1 st2 hr) h1

/-- Decoding a nonempty probability list strictly decreases the range when
every probability is strictly between 0 and 4096 and the range is at least
4096. -/

theorem arithBits_range_lt (ps : List Nat) :
    ∀ (st : ArithState) (bs : List Bool) (st' : ArithState),
      arithBits ps st = some (bs, st') →
      (∀ p ∈ ps, 0 < p ∧ p < 4096) → 4096 ≤ st.range → ps ≠ [] →
      st'.range < st.range := by
  induction ps with
  | nil =>
    intro st bs st' h hall hrange hne
    exact absurd rfl hne
  | cons p ps ih =>
    intro st bs st' h hall hrange _
    simp only [arithBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have hp := hall p (by simp)
      have h1 := arithBit_range_lt p st b st1 hb hp.1 hp.2 hrange
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.lt_of_le_of_lt (arithBits_range_le ps st1 bs1 st2 hr) h1


/-- End-to-end SOF11 byte path over the plain arithmetic kernel: two output
bytes per probability, and the returned state keeps the code inside a
positive range that never grew, with a non-increasing code. -/
theorem sof11DecodeBytes_spec (w : Nat) (ps : List Nat) (st : ArithState)
    {out : Array UInt8} {st' : ArithState}
    (h : sof11DecodeBytes w ps st = some (out, st'))
    (hcode : st.code < st.range) (hrange : 0 < st.range) :
    out.size = 2 * ps.length ∧ st'.code < st'.range ∧ 0 < st'.range ∧
      st'.range ≤ st.range ∧ st'.code ≤ st.code := by
  have hsize : out.size = 2 * ps.length := sof11DecodeBytes_size w ps st h
  unfold sof11DecodeBytes at h
  cases hb : arithBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hsize, arithBits_code_lt_range ps st bs st1 hb hcode,
      arithBits_range_pos ps st bs st1 hb hrange hcode,
      arithBits_range_le ps st bs st1 hb, arithBits_code_le ps st bs st1 hb⟩


/-- Byte provenance of the SOF11 byte path: every output byte is the low or
high byte of some scanned sample of the decoded bit stream. -/
theorem sof11DecodeBytes_mem (w : Nat) (ps : List Nat) (st : ArithState)
    {out : Array UInt8} {st' : ArithState}
    (h : sof11DecodeBytes w ps st = some (out, st'))
    {b : UInt8} (hb : b ∈ out.toList) :
    ∃ (bs : List Bool) (st1 : ArithState) (v : Nat),
      arithBits ps st = some (bs, st1) ∧
      v ∈ (sof11Scan w (bitsToDiffs bs)).toList ∧
      (b = UInt8.ofNat (v &&& 255) ∨ b = UInt8.ofNat ((v >>> 8) &&& 255)) := by
  obtain ⟨bs, st1, hb1, _, rfl, _⟩ := sof11DecodeBytes_pair_toNat w ps st h
  obtain ⟨v, hv, hbv⟩ := sof11ScanBytes_mem w (bitsToDiffs bs) hb
  exact ⟨bs, st1, v, hb1, hv, hbv⟩


/-- The decision bit records which half the code fell into. -/
theorem arithBit_bit (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) :
    (b = true ↔ st.range * p / 4096 ≤ st.code) ∧
    (b = false ↔ st.code < st.range * p / 4096) := by
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · rename_i hlt
      cases h
      constructor <;> simp [hlt]
    · rename_i hnlt
      cases h
      constructor <;> simp <;> omega


/-- One fold step: the bit list is the head decision cons the tail bits. -/
theorem arithBits_cons (p : Nat) (ps : List Nat) (st : ArithState) :
    arithBits (p :: ps) st =
      (match arithBit p st with
       | none => none
       | some (b, st1) => (arithBits ps st1).map (fun x => (b :: x.1, x.2))) := by
  cases h : arithBit p st with
  | none => simp [arithBits, h]
  | some x =>
    rcases x with ⟨b, st1⟩
    simp only [arithBits, h]
    cases arithBits ps st1 <;> simp


/-- Head decomposition: a successful decode exposes the first decision and
the tail decode. -/
theorem arithBits_head (p : Nat) (ps : List Nat) (st : ArithState) (bs : List Bool)
    (st' : ArithState) (h : arithBits (p :: ps) st = some (bs, st')) :
    ∃ b bs1 st1, bs = b :: bs1 ∧ arithBit p st = some (b, st1) ∧
      arithBits ps st1 = some (bs1, st') := by
  rw [arithBits_cons] at h
  cases hb : arithBit p st with
  | none => simp [hb] at h
  | some x =>
    rcases x with ⟨b, st1⟩
    simp only [hb] at h
    cases ht : arithBits ps st1 with
    | none => simp [ht] at h
    | some y =>
      rcases y with ⟨bs1, st2⟩
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, bs1, st1, rfl, rfl, ht⟩


/-- Range conservation: the observed piece plus the other split piece is
the original range. -/
theorem arithBit_range_add (p : Nat) (st : ArithState) (b : Bool) (st' : ArithState)
    (h : arithBit p st = some (b, st')) (hp : p ≤ 4096) :
    st'.range + (if b then st.range * p / 4096 else st.range - st.range * p / 4096) =
      st.range := by
  have hsplit : st.range * p / 4096 ≤ st.range := by
    calc st.range * p / 4096 ≤ st.range * 4096 / 4096 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hp)
      _ = st.range := by simp
  unfold arithBit at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · rename_i hlt
      cases h
      simp only [Bool.false_eq_true, if_false]
      omega
    · rename_i hnlt
      cases h
      simp only [if_true]
      omega

end Dng
