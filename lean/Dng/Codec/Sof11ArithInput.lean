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

/-- One renormalising binary decision. -/
def arithInputBit (p : Nat) (st : ArithInput) : Option (Bool × ArithInput) :=
  if st.range == 0 || 4096 < p then none
  else
    let split := st.range * p / 4096
    let st1 :=
      if st.code < split then { st with range := split }
      else { st with range := st.range - split, code := st.code - split }
    some (st.code < split, arithRenorm st1)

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

end Dng
