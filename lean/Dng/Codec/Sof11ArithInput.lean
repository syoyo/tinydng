import Dng.Codec.Sof11Arithmetic

/-!
# Byte-input renormalising arithmetic decision model

`ArithInput` adds a byte stream and a byte cursor to the range-decoder
kernel.  `arithRenorm` consumes the next byte whenever the current range
falls below 256, and the `arithInputBit(s)` functions decode with that
renormalisation.  This is a formal model of the byte-input arithmetic path
used by SOF11, not a full JPEG arithmetic-coded marker parser.
-/

namespace Dng

structure ArithInput where
  data : ByteArray := ⟨#[]⟩
  pos : Nat := 0
  range : Nat := 4096
  code : Nat := 0
  deriving Inhabited, Repr

/-- Consume one byte when the range is small.  The cursor never exceeds the
input length. -/
def arithRenorm (st : ArithInput) : ArithInput :=
  if st.range >= 256 then st
  else
    let b : UInt8 := if st.pos < st.data.size then st.data[st.pos]! else 0
    { st with
      range := st.range * 256,
      code := st.code * 256 + b.toNat,
      pos := if st.pos < st.data.size then st.pos + 1 else st.pos }

theorem arithRenorm_pos_le (st : ArithInput) (h : st.pos ≤ st.data.size) :
    (arithRenorm st).pos ≤ st.data.size := by
  unfold arithRenorm
  split
  · exact h
  · split <;> simp <;> omega

/-- Renormalisation never changes the input bytes. -/
theorem arithRenorm_data (st : ArithInput) : (arithRenorm st).data = st.data := by
  unfold arithRenorm
  split <;> rfl

/-- Renormalisation preserves the code-inside-range invariant. -/
theorem arithRenorm_code_lt_range (st : ArithInput) (h : st.code < st.range) :
    (arithRenorm st).code < (arithRenorm st).range := by
  unfold arithRenorm
  split
  · exact h
  · rename_i hsmall
    simp only
    have hb : (if st.pos < st.data.size then st.data[st.pos]! else (0 : UInt8)).toNat < 256 := by
      split
      · simpa using UInt8.toNat_lt st.data[st.pos]!
      · simp
    omega

/-- Renormalisation restores at least 8 bits of range. -/
theorem arithRenorm_range_ge_256 (st : ArithInput) (h : 0 < st.range) :
    256 ≤ (arithRenorm st).range := by
  unfold arithRenorm
  split
  · rename_i hge
    omega
  · simp only
    have h1 : 1 ≤ st.range := h
    simpa using Nat.mul_le_mul_right 256 h1

/-- Renormalisation is the identity on states whose range is already at
least 256. -/
theorem arithRenorm_eq_self (st : ArithInput) (h : 256 ≤ st.range) :
    arithRenorm st = st := by
  unfold arithRenorm
  rw [if_pos h]

/-- Renormalisation never shrinks the range. -/
theorem arithRenorm_range_mono (st : ArithInput) : st.range ≤ (arithRenorm st).range := by
  unfold arithRenorm
  split
  · exact Nat.le_refl _
  · simp only
    omega

/-- Renormalisation multiplies the range by at most 256. -/
theorem arithRenorm_range_le_mul (st : ArithInput) :
    (arithRenorm st).range ≤ st.range * 256 := by
  unfold arithRenorm
  split
  · omega
  · split <;> simp <;> omega

/-- Renormalisation is idempotent once the range is positive. -/
theorem arithRenorm_idem (st : ArithInput) (h : 0 < st.range) :
    arithRenorm (arithRenorm st) = arithRenorm st :=
  arithRenorm_eq_self _ (arithRenorm_range_ge_256 st h)

/-- One renormalising binary decision. -/
def arithInputBit (p : Nat) (st : ArithInput) : Option (Bool × ArithInput) :=
  if st.range == 0 || 4096 < p then none
  else
    let split := st.range * p / 4096
    let st1 :=
      if st.code < split then { st with range := split }
      else { st with range := st.range - split, code := st.code - split }
    some (st.code < split, arithRenorm st1)

/-- A successful renormalising decision keeps the code inside the range. -/
theorem arithInputBit_code_lt_range (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) (hcode : st.code < st.range) :
    st'.code < st'.range := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact arithRenorm_code_lt_range _ hlt
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact arithRenorm_code_lt_range _ (Nat.sub_lt_sub_right (by omega) hcode)

/-- A successful renormalising decision leaves a positive range. -/
theorem arithInputBit_range_pos (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) (hcode : st.code < st.range) :
    0 < st'.range := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have := arithRenorm_range_ge_256 { st with range := st.range * p / 4096 }
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
      omega
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have := arithRenorm_range_ge_256
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }
        (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hlt) hcode))
      omega

/-- A successful renormalising decision leaves at least 8 bits of range. -/
theorem arithInputBit_range_ge_256 (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) (hcode : st.code < st.range) :
    256 ≤ st'.range := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact arithRenorm_range_ge_256 _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact arithRenorm_range_ge_256 _
        (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hlt) hcode))

/-- A successful decision multiplies the range by at most 256. -/
theorem arithInputBit_range_le_mul (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) : st'.range ≤ st.range * 256 := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    have hp : p ≤ 4096 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
      omega
    by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hb := arithRenorm_range_le_mul { st with range := st.range * p / 4096 }
      have hsplit : st.range * p / 4096 ≤ st.range := by
        calc st.range * p / 4096 ≤ st.range * 4096 / 4096 :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ hp)
          _ = st.range := by simp
      exact Nat.le_trans hb (Nat.mul_le_mul_right 256 hsplit)
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hb := arithRenorm_range_le_mul
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }
      exact Nat.le_trans hb (Nat.mul_le_mul_right 256 (Nat.sub_le _ _))

/-- A successful renormalising decision keeps the byte cursor inside the
input. -/
theorem arithInputBit_pos_le (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) (hpos : st.pos ≤ st.data.size) :
    st'.pos ≤ st'.data.size := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa [arithRenorm_data] using arithRenorm_pos_le { st with range := st.range * p / 4096 } hpos
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa [arithRenorm_data] using arithRenorm_pos_le
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 } hpos

/-- A successful renormalising decision never modifies the input bytes. -/
theorem arithInputBit_data (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) : st'.data = st.data := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_data { st with range := st.range * p / 4096 }
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_data
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }

/-- Renormalisation never moves the byte cursor backwards. -/
theorem arithRenorm_pos_mono (st : ArithInput) : st.pos ≤ (arithRenorm st).pos := by
  unfold arithRenorm
  split
  · exact Nat.le_refl _
  · split <;> simp <;> omega

/-- Renormalisation advances the byte cursor by at most one byte. -/
theorem arithRenorm_pos_succ_le (st : ArithInput) : (arithRenorm st).pos ≤ st.pos + 1 := by
  unfold arithRenorm
  split
  · omega
  · split <;> simp <;> omega

/-- A successful renormalising decision never moves the byte cursor
backwards. -/
theorem arithInputBit_pos_mono (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) : st.pos ≤ st'.pos := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_mono { st with range := st.range * p / 4096 }
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_mono
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }

/-- A successful renormalising decision advances the byte cursor by at most
one byte. -/
theorem arithInputBit_pos_succ_le (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) : st'.pos ≤ st.pos + 1 := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_succ_le { st with range := st.range * p / 4096 }
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_succ_le
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }

/-- Decode a list of renormalising binary decisions. -/
def arithInputBits : List Nat → ArithInput → Option (List Bool × ArithInput)
  | [], st => some ([], st)
  | p :: ps, st =>
    match arithInputBit p st with
    | none => none
    | some (b, st') =>
      match arithInputBits ps st' with
      | none => none
      | some (bs, st'') => some (b :: bs, st'')

theorem arithInputBits_length (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → bs.length = ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih st1 bs1 st2 hr]

/-- Decoding a probability list preserves the code-inside-range invariant. -/
theorem arithInputBits_code_lt_range (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st.code < st.range →
      st'.code < st'.range := by
  induction ps with
  | nil =>
    intro st bs st' h hcode
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact hcode
  | cons p ps ih =>
    intro st bs st' h hcode
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih st1 bs1 st2 hr (arithInputBit_code_lt_range p st b st1 hb hcode)

/-- Decoding a probability list keeps the range positive while the code stays
inside it. -/
theorem arithInputBits_range_pos (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → 0 < st.range → st.code < st.range →
      0 < st'.range := by
  induction ps with
  | nil =>
    intro st bs st' h hpos hcode
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact hpos
  | cons p ps ih =>
    intro st bs st' h hpos hcode
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih st1 bs1 st2 hr (arithInputBit_range_pos p st b st1 hb hcode)
          (arithInputBit_code_lt_range p st b st1 hb hcode)

/-- Decoding leaves at least 8 bits of range, or did nothing at all. -/
theorem arithInputBits_range_ge_256_or (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st.code < st.range →
      256 ≤ st'.range ∨ (ps = [] ∧ st' = st) := by
  induction ps with
  | nil =>
    intro st bs st' h hcode
    right
    constructor
    · rfl
    · simp [arithInputBits] at h
      exact h.2.symm
  | cons p ps ih =>
    intro st bs st' h hcode
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have h1range : 256 ≤ st1.range := arithInputBit_range_ge_256 p st b st1 hb hcode
      have h1code : st1.code < st1.range := arithInputBit_code_lt_range p st b st1 hb hcode
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        rcases ih st1 bs1 st2 hr h1code with hge | ⟨hps, hst⟩
        · exact Or.inl hge
        · exact Or.inl (by subst hst; exact h1range)

/-- Decoding a nonempty probability list leaves at least 8 bits of range. -/
theorem arithInputBits_range_ge_256 (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → ps ≠ [] → st.code < st.range →
      256 ≤ st'.range := by
  intro st bs st' h hne hcode
  rcases arithInputBits_range_ge_256_or ps st bs st' h hcode with hge | ⟨hps, _⟩
  · exact hge
  · exact absurd hps hne

/-- Decoding multiplies the range by at most 256 per probability. -/
theorem arithInputBits_range_le_mul_pow (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      st'.range ≤ st.range * 256 ^ ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := arithInputBit_range_le_mul p st b st1 hb
        have h2 := ih st1 bs1 st2 hr
        simp only [List.length_cons]
        calc st2.range ≤ st1.range * 256 ^ ps.length := h2
          _ ≤ (st.range * 256) * 256 ^ ps.length := Nat.mul_le_mul_right _ h1
          _ = st.range * 256 ^ (ps.length + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm 256 (256 ^ ps.length), ← Nat.pow_succ]

/-- Decoding a probability list keeps the byte cursor inside the input. -/
theorem arithInputBits_pos_le (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st.pos ≤ st.data.size →
      st'.pos ≤ st'.data.size := by
  induction ps with
  | nil =>
    intro st bs st' h hpos
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact hpos
  | cons p ps ih =>
    intro st bs st' h hpos
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih st1 bs1 st2 hr (arithInputBit_pos_le p st b st1 hb hpos)

/-- Decoding a probability list never modifies the input bytes. -/
theorem arithInputBits_data (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st'.data = st.data := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [ih st1 bs1 st2 hr, arithInputBit_data p st b st1 hb]

/-- Decoding a probability list never moves the byte cursor backwards. -/
theorem arithInputBits_pos_mono (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st.pos ≤ st'.pos := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.le_refl _
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.le_trans (arithInputBit_pos_mono p st b st1 hb) (ih st1 bs1 st2 hr)

/-- Decoding a probability list advances the byte cursor by at most one byte
per probability. -/
theorem arithInputBits_pos_le_length (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → st'.pos ≤ st.pos + ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := arithInputBit_pos_succ_le p st b st1 hb
        have h2 := ih st1 bs1 st2 hr
        simp only [List.length_cons]
        omega

/-- End-to-end byte-input SOF11 path. -/
def sof11DecodeBytesFromInput (w : Nat) (ps : List Nat) (st : ArithInput) :
    Option (Array UInt8 × ArithInput) := do
  let (bs, st') ← arithInputBits ps st
  pure (sof11ScanBytes w (bitsToDiffs bs), st')

theorem sof11DecodeBytesFromInput_size (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st')) :
    out.size = 2 * ps.length := by
  unfold sof11DecodeBytesFromInput at h
  cases hb : arithInputBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    rw [sof11ScanBytes_size, bitsToDiffs_size,
      arithInputBits_length ps st bs st1 hb]

/-- The byte-input SOF11 path multiplies the range by at most 256 per
probability. -/
theorem sof11DecodeBytesFromInput_range_le_mul_pow (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st')) :
    st'.range ≤ st.range * 256 ^ ps.length := by
  unfold sof11DecodeBytesFromInput at h
  cases hb : arithInputBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨_, rfl⟩
    exact arithInputBits_range_le_mul_pow ps st bs st1 hb

/-- End-to-end byte-input SOF11 path: the output is two bytes per
probability; the returned cursor stays inside the input, never moves
backwards, and advances by at most one byte per probability; a code inside a
positive range stays inside a positive range; and a nonempty probability
list leaves at least 8 bits of range. -/
theorem sof11DecodeBytesFromInput_spec (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st'))
    (hpos : st.pos ≤ st.data.size) (hcode : st.code < st.range) (hrange : 0 < st.range)
    (hne : ps ≠ []) :
    out.size = 2 * ps.length ∧ st'.pos ≤ st'.data.size ∧ st.pos ≤ st'.pos ∧
      st'.pos ≤ st.pos + ps.length ∧ st'.code < st'.range ∧ 0 < st'.range ∧
      256 ≤ st'.range ∧ st'.range ≤ st.range * 256 ^ ps.length := by
  have hsize : out.size = 2 * ps.length := sof11DecodeBytesFromInput_size w ps st h
  have hrbound := sof11DecodeBytesFromInput_range_le_mul_pow w ps st h
  unfold sof11DecodeBytesFromInput at h
  cases hb : arithInputBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hsize, arithInputBits_pos_le ps st bs st1 hb hpos,
      arithInputBits_pos_mono ps st bs st1 hb,
      arithInputBits_pos_le_length ps st bs st1 hb,
      arithInputBits_code_lt_range ps st bs st1 hb hcode,
      arithInputBits_range_pos ps st bs st1 hb hrange hcode,
      arithInputBits_range_ge_256 ps st bs st1 hb hne hcode,
      hrbound⟩

/-- The byte-input SOF11 path never modifies the input bytes. -/
theorem sof11DecodeBytesFromInput_data (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st')) :
    st'.data = st.data := by
  unfold sof11DecodeBytesFromInput at h
  cases hb : arithInputBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨_, rfl⟩
    exact arithInputBits_data ps st bs st1 hb



/-- End-to-end SOF11 byte path: the output is the scan bytes of the decoded
bit stream, and every 16-bit sample is recoverable from its little-endian
byte pair. -/
theorem sof11DecodeBytesFromInput_pair_toNat (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st')) :
    ∃ (bs : List Bool) (st1 : ArithInput),
      arithInputBits ps st = some (bs, st1) ∧ st' = st1 ∧
      out = sof11ScanBytes w (bitsToDiffs bs) ∧
      ∀ (i : Nat) (hi : i < bs.length),
        ((out.toList[2 * i]!).toNat + (out.toList[2 * i + 1]!).toNat * 256) =
          (sof11Scan w (bitsToDiffs bs))[i]'(by rw [sof11Scan_size, bitsToDiffs_size]; exact hi) := by
  unfold sof11DecodeBytesFromInput at h
  cases hb : arithInputBits ps st with
  | none => simp [hb] at h
  | some r =>
    rcases r with ⟨bs, st1⟩
    simp only [hb] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨bs, st1, rfl, rfl, rfl, fun i hi => ?_⟩
    exact sof11ScanBytes_pair_toNat w (bitsToDiffs bs)
      (by rw [sof11Scan_size, bitsToDiffs_size]; exact hi)


/-- Byte provenance of the end-to-end SOF11 path: every output byte is the
low or high byte of some scanned sample of the decoded bit stream. -/
theorem sof11DecodeBytesFromInput_mem (w : Nat) (ps : List Nat) (st : ArithInput)
    {out : Array UInt8} {st' : ArithInput}
    (h : sof11DecodeBytesFromInput w ps st = some (out, st'))
    {b : UInt8} (hb : b ∈ out.toList) :
    ∃ (bs : List Bool) (st1 : ArithInput) (v : Nat),
      arithInputBits ps st = some (bs, st1) ∧
      v ∈ (sof11Scan w (bitsToDiffs bs)).toList ∧
      (b = UInt8.ofNat (v &&& 255) ∨ b = UInt8.ofNat ((v >>> 8) &&& 255)) := by
  obtain ⟨bs, st1, hb1, _, rfl, _⟩ := sof11DecodeBytesFromInput_pair_toNat w ps st h
  obtain ⟨v, hv, hbv⟩ := sof11ScanBytes_mem w (bitsToDiffs bs) hb
  exact ⟨bs, st1, v, hb1, hv, hbv⟩


/-- A decision strictly multiplies the range by less than 256 when the
probability is strictly between 0 and 4096 and the range is at least 4096.
(The plain `st'.range < st.range` analogue is false: renormalisation can
multiply a small split by 256.) -/
theorem arithInputBit_range_lt_mul (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) (hp0 : 0 < p) (hp : p < 4096)
    (hrange : 4096 ≤ st.range) : st'.range < st.range * 256 := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hsplit_lt : st.range * p / 4096 < st.range := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)]
        exact Nat.mul_lt_mul_of_pos_left hp (by omega)
      exact Nat.lt_of_le_of_lt (arithRenorm_range_le_mul _)
        (Nat.mul_lt_mul_of_pos_right hsplit_lt (by decide))
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hsplit_pos : 0 < st.range * p / 4096 := by
        apply Nat.div_pos
        · have := Nat.mul_le_mul hrange hp0
          simpa using this
        · decide
      have hsub : st.range - st.range * p / 4096 < st.range := by omega
      exact Nat.lt_of_le_of_lt (arithRenorm_range_le_mul _)
        (Nat.mul_lt_mul_of_pos_right hsub (by decide))

/-- Decoding a nonempty probability list multiplies the range by strictly
less than `256 ^ ps.length`. -/
theorem arithInputBits_range_lt_mul_pow (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      (∀ p ∈ ps, 0 < p ∧ p < 4096) → 4096 ≤ st.range → ps ≠ [] →
      st'.range < st.range * 256 ^ ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h hall hrange hne
    exact absurd rfl hne
  | cons p ps ih =>
    intro st bs st' h hall hrange _
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have hp := hall p (by simp)
      have h1 := arithInputBit_range_lt_mul p st b st1 hb hp.1 hp.2 hrange
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h2 := arithInputBits_range_le_mul_pow ps st1 bs1 st2 hr
        simp only [List.length_cons]
        calc st2.range ≤ st1.range * 256 ^ ps.length := h2
          _ < (st.range * 256) * 256 ^ ps.length :=
              Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
          _ = st.range * 256 ^ (ps.length + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm 256 (256 ^ ps.length), ← Nat.pow_succ]


/-- A renormalised range is either zero or already at least 256. -/
theorem arithRenorm_range_eq_zero_or_ge_256 (st : ArithInput) :
    (arithRenorm st).range = 0 ∨ 256 ≤ (arithRenorm st).range := by
  unfold arithRenorm
  split
  · rename_i hge
    exact Or.inr hge
  · simp only
    by_cases h : st.range = 0
    · left
      rw [h]
    · right
      have := Nat.mul_le_mul_right 256 (Nat.pos_of_ne_zero h)
      simpa using this

/-- The range after a renormalising decision is one of the two renormalised
split pieces. -/
theorem arithInputBit_range_cases (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) :
    st'.range = (arithRenorm { st with range := st.range * p / 4096 }).range ∨
    st'.range = (arithRenorm { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }).range := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact Or.inl rfl
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact Or.inr rfl

/-- Along a decode the range is either zero or already renormalised to at
least 256, unless nothing happened at all. -/
theorem arithInputBits_range_eq_zero_or_ge_256_or (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      st'.range = 0 ∨ 256 ≤ st'.range ∨ st' = st := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr rfl)
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have h1 : st1.range = 0 ∨ 256 ≤ st1.range := by
        rcases arithInputBit_range_cases p st b st1 hb with hc | hc <;> rw [hc]
        · exact arithRenorm_range_eq_zero_or_ge_256 _
        · exact arithRenorm_range_eq_zero_or_ge_256 _
      cases hb2 : arithInputBits ps st1 with
      | none => simp [hb2] at h
      | some r =>
        rcases r with ⟨bs1, st2⟩
        have hih := ih st1 bs1 st2 hb2
        simp only [hb2] at h
        rcases h with ⟨rfl, rfl⟩
        rcases hih with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · subst h2
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)


/-- Renormalisation either leaves the code alone or shifts it in one byte. -/
theorem arithRenorm_code (st : ArithInput) :
    (arithRenorm st).code = st.code ∨
    (arithRenorm st).code = st.code * 256 +
      (if st.pos < st.data.size then st.data[st.pos]!.toNat else 0) := by
  unfold arithRenorm
  split
  · exact Or.inl rfl
  · dsimp only
    right
    split <;> rfl

/-- The code after a decision is the renormalised code of one of the two
split pieces. -/
theorem arithInputBit_code_cases (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) :
    st'.code = (arithRenorm { st with range := st.range * p / 4096 }).code ∨
    st'.code = (arithRenorm { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }).code := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact Or.inl rfl
    · simp only [hlt, ↓reduceIte] at h
      cases h
      exact Or.inr rfl

/-- A decision leaves the code below `(code + 1) * 256`. -/
theorem arithInputBit_code_lt (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) : st'.code < (st.code + 1) * 256 := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hguard
    have hp : p ≤ 4096 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
      omega
    by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hsplit : st.range * p / 4096 ≤ st.range := by
        calc st.range * p / 4096 ≤ st.range * 4096 / 4096 :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ hp)
          _ = st.range := by simp
      have hbo : (if st.pos < st.data.size then st.data[st.pos]!.toNat else 0) < 256 := by
        split
        · simpa using UInt8.toNat_lt st.data[st.pos]!
        · omega
      rcases arithRenorm_code { st with range := st.range * p / 4096 } with hc | hc <;> rw [hc] <;> dsimp only
      · omega
      · omega
    · simp only [hlt, ↓reduceIte] at h
      cases h
      have hbo : (if st.pos < st.data.size then st.data[st.pos]!.toNat else 0) < 256 := by
        split
        · simpa using UInt8.toNat_lt st.data[st.pos]!
        · omega
      rcases arithRenorm_code
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 } with hc | hc <;> rw [hc] <;> dsimp only
      · omega
      · omega

/-- Decoding keeps the code below `(code + 1) * 256 ^ ps.length`. -/
theorem arithInputBits_code_lt (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      st'.code < (st.code + 1) * 256 ^ ps.length := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have h1 := arithInputBit_code_lt p st b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h2 := ih st1 bs1 st2 hr
        simp only [List.length_cons]
        calc st2.code < (st1.code + 1) * 256 ^ ps.length := h2
          _ ≤ ((st.code + 1) * 256) * 256 ^ ps.length :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (st.code + 1) * 256 ^ (ps.length + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm 256 (256 ^ ps.length), ← Nat.pow_succ]


/-- A decode from an already-normalised range stays normalised. -/
theorem arithInputBits_range_eq_zero_or_ge_256_of (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      (st.range = 0 ∨ 256 ≤ st.range) → st'.range = 0 ∨ 256 ≤ st'.range := by
  intro st bs st' h hnorm
  rcases arithInputBits_range_eq_zero_or_ge_256_or ps st bs st' h with h2 | h2 | h2
  · exact Or.inl h2
  · exact Or.inr h2
  · subst h2
    exact hnorm

/-- A nonempty byte-input decode leaves range 0 or at least 256. -/
theorem arithInputBits_range_eq_zero_or_ge_256 (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') → ps ≠ [] →
      st'.range = 0 ∨ 256 ≤ st'.range := by
  intro st bs st' h hne
  cases ps with
  | nil => exact absurd rfl hne
  | cons p ps =>
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        have h1 : st1.range = 0 ∨ 256 ≤ st1.range := by
          rcases arithInputBit_range_cases p st b st1 hb with hc | hc <;> rw [hc]
          · exact arithRenorm_range_eq_zero_or_ge_256 _
          · exact arithRenorm_range_eq_zero_or_ge_256 _
        have h2 := arithInputBits_range_eq_zero_or_ge_256_of ps st1 bs1 st2 hr h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact h2

/-- Renormalisation keeps the cursor or advances it by exactly one byte. -/
theorem arithRenorm_pos_cases (st : ArithInput) :
    (arithRenorm st).pos = st.pos ∨ (arithRenorm st).pos = st.pos + 1 := by
  unfold arithRenorm
  split
  · exact Or.inl rfl
  · dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- A decision keeps the cursor or advances it by exactly one byte. -/
theorem arithInputBit_pos_cases (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) :
    st'.pos = st.pos ∨ st'.pos = st.pos + 1 := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_cases { st with range := st.range * p / 4096 }
    · simp only [hlt, ↓reduceIte] at h
      cases h
      simpa using arithRenorm_pos_cases
        { st with range := st.range - st.range * p / 4096, code := st.code - st.range * p / 4096 }

/-- Decoding advances the cursor by some `k` no larger than the number of
probabilities. -/
theorem arithInputBits_pos_eq_add (ps : List Nat) :
    ∀ (st : ArithInput) (bs : List Bool) (st' : ArithInput),
      arithInputBits ps st = some (bs, st') →
      ∃ k, k ≤ ps.length ∧ st'.pos = st.pos + k := by
  induction ps with
  | nil =>
    intro st bs st' h
    simp [arithInputBits] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, by simp, by simp⟩
  | cons p ps ih =>
    intro st bs st' h
    simp only [arithInputBits] at h
    split at h
    · simp at h
    · rename_i b st1 hb
      have h1 := arithInputBit_pos_cases p st b st1 hb
      split at h
      · simp at h
      · rename_i bs1 st2 hr
        obtain ⟨k, hk, hst⟩ := ih st1 bs1 st2 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases h1 with h1 | h1
        · exact ⟨k, by simp; omega, by omega⟩
        · exact ⟨k + 1, by simp; omega, by omega⟩


/-- The decision bit records which half the code fell into. Note that here
the low half is `true` (`b = st.code < split`), unlike `arithBit`. -/
theorem arithInputBit_bit (p : Nat) (st : ArithInput) (b : Bool) (st' : ArithInput)
    (h : arithInputBit p st = some (b, st')) :
    (b = true ↔ st.code < st.range * p / 4096) ∧
    (b = false ↔ st.range * p / 4096 ≤ st.code) := by
  unfold arithInputBit at h
  dsimp only at h
  split at h
  · simp at h
  · by_cases hlt : st.code < st.range * p / 4096
    · simp only [hlt, ↓reduceIte] at h
      cases h
      constructor <;> simp [hlt]
    · simp only [hlt, ↓reduceIte] at h
      cases h
      constructor <;> simp <;> omega


/-- One fold step: the bit list is the head decision cons the tail bits. -/
theorem arithInputBits_cons (p : Nat) (ps : List Nat) (st : ArithInput) :
    arithInputBits (p :: ps) st =
      (match arithInputBit p st with
       | none => none
       | some (b, st1) => (arithInputBits ps st1).map (fun x => (b :: x.1, x.2))) := by
  cases h : arithInputBit p st with
  | none => simp [arithInputBits, h]
  | some x =>
    rcases x with ⟨b, st1⟩
    simp only [arithInputBits, h]
    cases arithInputBits ps st1 <;> simp


/-- Head decomposition: a successful decode exposes the first decision and
the tail decode. -/
theorem arithInputBits_head (p : Nat) (ps : List Nat) (st : ArithInput) (bs : List Bool)
    (st' : ArithInput) (h : arithInputBits (p :: ps) st = some (bs, st')) :
    ∃ b bs1 st1, bs = b :: bs1 ∧ arithInputBit p st = some (b, st1) ∧
      arithInputBits ps st1 = some (bs1, st') := by
  rw [arithInputBits_cons] at h
  cases hb : arithInputBit p st with
  | none => simp [hb] at h
  | some x =>
    rcases x with ⟨b, st1⟩
    simp only [hb] at h
    cases ht : arithInputBits ps st1 with
    | none => simp [ht] at h
    | some y =>
      rcases y with ⟨bs1, st2⟩
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, bs1, st1, rfl, rfl, ht⟩


/-- Renormalisation either keeps the range or scales it by 256. -/
theorem arithRenorm_range_cases (st : ArithInput) :
    (arithRenorm st).range = st.range ∨ (arithRenorm st).range = st.range * 256 := by
  unfold arithRenorm
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inr rfl

end Dng
