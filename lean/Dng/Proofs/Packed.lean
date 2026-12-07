import Dng.Proofs.Unpack

/-!
# Packed-sample (1..15-bit) bit-refill invariants

The packed branch of `unpackBlock` decodes MSB-first samples by maintaining a
bit buffer `(rp, bb, nb)`: `rp` is the next source byte, `bb` holds the `nb`
not-yet-consumed bits.  `refill` loads whole bytes (MSB-first) until at least
`bps` bits are buffered.

This module proves the core invariant of that refill loop: after `refill`, the
buffer holds exactly the bytes it consumed, shifted in at the low end:

* `nb' = nb + 8 * (rp' - rp)` (`refill_spec`, first component), and
* `bb' = bb * 256 ^ (rp' - rp) + bytesBE rp (rp' - rp)` (`refill_spec`,
  second component), i.e. the big-endian accumulation of the freshly loaded
  bytes.

`bytesBE src k rp` is the big-endian value of the `k` source bytes starting at
`rp`.  `bytesBE_front` and `refill_rp_ge` are the supporting lemmas.

`refill` here is a standalone restatement of the nested `let rec refill` in
`Dng/Codec/Unpack.lean` (`unpackBlock`'s packed branch); the byte-load step and
stop condition match it exactly.  These are the building blocks for the
value-level packed-sample specification (P4.6).
-/

namespace Dng

/-- Big-endian value of the `k` source bytes starting at byte `rp0`
(most-significant byte first). -/
def bytesBE (src : ByteArray) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, rp0 => bytesBE src k rp0 * 256 + src[rp0 + k]!.toNat

/-- Bit-buffer refill: load whole source bytes (MSB-first) until `nb ≥ bps`
at most `fuel` times.  `(rp, bb, nb)` is the result triple. -/
def refill (src : ByteArray) (bps : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, rp, bb, nb => (rp, bb, nb)
  | f + 1, rp, bb, nb =>
    if nb >= bps then (rp, bb, nb)
    else refill src bps f (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)
termination_by fuel _ _ _ => fuel

/-- Prepending the byte at `rp0` as the most-significant byte. -/
theorem bytesBE_front (src : ByteArray) : ∀ (k rp0 : Nat),
    bytesBE src (k + 1) rp0 = src[rp0]!.toNat * 256 ^ k + bytesBE src k (rp0 + 1) := by
  intro k
  induction k with
  | zero => intro rp0; simp [bytesBE]
  | succ k ih =>
    intro rp0
    rw [bytesBE, ih, bytesBE, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    congr 1
    rw [show rp0 + (k + 1) = rp0 + 1 + k by omega]

/-- Refill never moves the byte cursor backwards. -/
theorem refill_rp_ge (src : ByteArray) (bps : Nat) :
    ∀ (f rp bb nb : Nat), rp ≤ (refill src bps f rp bb nb).1 := by
  intro f
  induction f with
  | zero => intro rp bb nb; simp [refill]
  | succ f ih =>
    intro rp bb nb
    rw [refill]
    split
    · omega
    · have := ih (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8); omega

/-- Core refill invariant: after `refill`, the buffered bit count grew by
exactly `8` per consumed byte, and the buffer value is the old buffer shifted
left by those bits plus the big-endian bytes that were loaded. -/
theorem refill_spec (src : ByteArray) (bps : Nat) :
    ∀ (f rp bb nb : Nat),
      (refill src bps f rp bb nb).2.2 = nb + 8 * ((refill src bps f rp bb nb).1 - rp) ∧
      (refill src bps f rp bb nb).2.1 =
        bb * 256 ^ ((refill src bps f rp bb nb).1 - rp) +
          bytesBE src ((refill src bps f rp bb nb).1 - rp) rp := by
  intro f
  induction f with
  | zero =>
    intro rp bb nb
    refine ⟨?_, ?_⟩ <;> simp [refill, bytesBE]
  | succ f ih =>
    intro rp bb nb
    rw [refill]
    split
    · refine ⟨?_, ?_⟩ <;> simp [bytesBE]
    · obtain ⟨h1, h2⟩ := ih (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)
      have hge : rp + 1 ≤ (refill src bps f (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)).1 :=
        refill_rp_ge src bps f (rp + 1) _ _
      constructor
      · rw [h1]; omega
      · have hk : (refill src bps f (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)).1 - rp
            = ((refill src bps f (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)).1 - (rp + 1)) + 1 :=
          by omega
        rw [hk, Nat.pow_succ, bytesBE_front, h2]
        rw [Nat.add_mul]
        ac_rfl

end Dng
