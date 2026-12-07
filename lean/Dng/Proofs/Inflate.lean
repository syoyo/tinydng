import Dng.Codec.Inflate


/-!
# zlib / DEFLATE decoder properties

Machine-checked invariants for `IBit`, `copyMatch`, `inflateCodes`,
`decodeStored`, `decodeDynamic`, `decodeBlocks`, and `inflateZlib`:
* `IBit.bits` advances the bit cursor by `n` and returns an `n`-bit value,
* `IBit.raw` returns `n` bytes,
* every block decoder and `inflateZlib` respects `out.size ≤ cap`.
-/

namespace Dng

theorem IBit.bit_pos {r r' : IBit} {b : Bool} (h : r.bit = some (b, r')) :
    r'.pos = r.pos + 1 := by
  unfold IBit.bit at h
  split at h
  · cases h
    rfl
  · contradiction

theorem IBit.bits_go_pos :
    ∀ (k : Nat) (r : IBit) (acc bitval v : Nat) (r' : IBit),
      IBit.bits.go k r acc bitval = some (v, r') →
      r'.pos = r.pos + k := by
  intro k
  induction k with
  | zero =>
    intro r acc bitval v r' h
    simp [IBit.bits.go] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | succ f ih =>
    intro r acc bitval v r' h
    unfold IBit.bits.go at h
    cases hb : r.bit with
    | none => simp [hb] at h
    | some br =>
      rcases br with ⟨b, r1⟩
      simp only [hb] at h
      have hp1 := IBit.bit_pos hb
      have hp2 := ih r1 _ _ v r' h
      omega

theorem IBit.bits_pos {r r' : IBit} {n v : Nat} (h : r.bits n = some (v, r')) :
    r'.pos = r.pos + n :=
  IBit.bits_go_pos n r 0 1 v r' h

theorem IBit.bits_go_le :
    ∀ (k : Nat) (r : IBit) (acc bitval v : Nat) (r' : IBit),
      IBit.bits.go k r acc bitval = some (v, r') →
      v ≤ acc + bitval * (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro r acc bitval v r' h
    simp [IBit.bits.go] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ f ih =>
    intro r acc bitval v r' h
    unfold IBit.bits.go at h
    cases hb : r.bit with
    | none => simp [hb] at h
    | some br =>
      rcases br with ⟨b, r1⟩
      simp only [hb] at h
      have hle := ih r1 (acc + if b then bitval else 0) (bitval * 2) v r' h
      have hbit : (if b = true then bitval else 0) ≤ bitval := by cases b <;> simp
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      calc v ≤ (acc + if b then bitval else 0) + (bitval * 2) * (2 ^ f - 1) := hle
        _ ≤ acc + bitval + bitval * (2 * (2 ^ f - 1)) := by
            rw [Nat.mul_assoc]; omega
        _ = acc + bitval * (1 + 2 * (2 ^ f - 1)) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        _ = acc + bitval * (2 ^ (f + 1) - 1) := by
            congr 2; omega

theorem IBit.bits_lt {r r' : IBit} {n v : Nat} (h : r.bits n = some (v, r')) :
    v < 2 ^ n := by
  have hle := IBit.bits_go_le n r 0 1 v r' h
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem IBit.raw_size {r r' : IBit} {n : Nat} {bytes : ByteArray}
    (h : r.raw n = some (bytes, r')) :
    bytes.size = n := by
  unfold IBit.raw at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    cases h
    simp [Nat.min_eq_left hcond.2, Nat.add_sub_cancel_left]
  · contradiction

private theorem copyMatch_go_size (dist : Nat) :
    ∀ (k : Nat) (out : Array UInt8),
      (copyMatch.go dist k out).size = out.size + k := by
  intro k
  induction k with
  | zero => intro out; simp [copyMatch.go]
  | succ f ih =>
    intro out
    simp only [copyMatch.go, ih, Array.size_push]
    omega

theorem copyMatch_size_le {out out' : Array UInt8} {dist len cap : Nat}
    (h : copyMatch out dist len cap = some out') :
    out'.size = out.size + len ∧ out'.size ≤ cap := by
  unfold copyMatch at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
    cases h
    rw [copyMatch_go_size]
    omega

private theorem byteArray_foldl_loop_push_size (bytes : ByteArray) (stop : Nat) (hstop : stop ≤ bytes.size) :
    ∀ (n i : Nat) (acc : Array UInt8),
      n = stop - i →
      (ByteArray.foldlM.loop (m := Id) (fun a b => pure (a.push b)) bytes stop hstop n i acc).run.size =
        acc.size + (stop - i) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn
    simp [ByteArray.foldlM.loop, ← hn]
  | succ k ih =>
    intro i acc hn
    unfold ByteArray.foldlM.loop
    split
    · have hk : k = stop - (i + 1) := by omega
      have hrec := ih (i + 1) (acc.push (bytes[i])) hk
      dsimp only [Id.run, Bind.bind, Pure.pure] at hrec ⊢
      rw [hrec, Array.size_push]
      omega
    · omega

private theorem byteArray_foldl_push_size (bytes : ByteArray) (out : Array UInt8) :
    (bytes.foldl (fun a b => a.push b) out).size = out.size + bytes.size := by
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  simpa using byteArray_foldl_loop_push_size bytes bytes.size (Nat.le_refl _) bytes.size 0 out (by omega)

theorem decodeStored_size_le {r r' : IBit} {out out' : Array UInt8} {cap fuel : Nat}
    (h : decodeStored r out cap fuel = some (out', r')) :
    out'.size ≤ cap := by
  unfold decodeStored at h
  cases h1 : (r.align).bits 16 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨len, r1⟩
    simp only [h1] at h
    cases h2 : r1.bits 16 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨nlen, r2⟩
      simp only [h2] at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i hcap
          cases h3 : r2.raw len with
          | none => simp [h3] at h
          | some p3 =>
            rcases p3 with ⟨bytes, r3⟩
            simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [byteArray_foldl_push_size, IBit.raw_size h3]
            omega


theorem inflateCodesStep_size (r : IBit) (litH distH : HCode) (out : Array UInt8)
    (cap : Nat) (recur : IBit → Array UInt8 → Option (Array UInt8 × IBit))
    (hrecur : ∀ (r : IBit) (out : Array UInt8) (out' : Array UInt8) (r' : IBit),
      out.size ≤ cap → recur r out = some (out', r') → out'.size ≤ cap)
    (out' : Array UInt8) (r' : IBit)
    (h : inflateCodesStep r litH distH out cap recur = some (out', r'))
    (hle : out.size ≤ cap) : out'.size ≤ cap := by
  unfold inflateCodesStep at h
  cases hlit : litH.decode r with
  | none => simp [hlit] at h
  | some p =>
    rcases p with ⟨sym, r1⟩
    simp only [hlit] at h
    by_cases h256 : sym < 256
    · simp only [h256, ↓reduceIte] at h
      split at h
      · contradiction
      · rename_i hcap
        have hle1 : (out.push (UInt8.ofNat sym)).size ≤ cap := by
          simp only [Array.size_push]
          omega
        exact hrecur r1 _ out' r' hle1 h
    · simp only [h256, ↓reduceIte] at h
      by_cases heod : (sym == 256) = true
      · simp only [heod, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact hle
      · simp only [heod, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlen : sym ≥ 257 ∧ sym ≤ 285
        · simp only [hlen, ↓reduceIte] at h
          cases hle2 : r1.bits (lenExtra[sym - 257]!) with
          | none => simp [hle2] at h
          | some p2 =>
            rcases p2 with ⟨ev, r2⟩
            simp only [hle2] at h
            cases hdist : distH.decode r2 with
            | none => simp [hdist] at h
            | some p3 =>
              rcases p3 with ⟨dsym, r3⟩
              simp only [hdist] at h
              by_cases hdsym : dsym ≥ 30
              · simp [hdsym] at h
              · simp only [hdsym, ↓reduceIte] at h
                cases hdv : r3.bits (distExtra[dsym]!) with
                | none => simp [hdv] at h
                | some p4 =>
                  rcases p4 with ⟨dv, r4⟩
                  simp only [hdv] at h
                  cases hcm : copyMatch out (distBase[dsym]! + dv) (lenBase[sym - 257]! + ev) cap with
                  | none => simp [hcm] at h
                  | some out1 =>
                    simp only [hcm] at h
                    exact hrecur r4 out1 out' r' (copyMatch_size_le hcm).2 h
        · simp [hlen] at h



theorem inflateCodes_size_le (litH distH : HCode) (cap : Nat) :
    ∀ (fuel : Nat) (r r' : IBit) (out out' : Array UInt8),
      out.size ≤ cap →
      inflateCodes r litH distH out cap fuel = some (out', r') →
      out'.size ≤ cap := by
  intro fuel
  induction fuel with
  | zero =>
    intro r r' out out' hle h
    simp [inflateCodes] at h
  | succ f ih =>
    intro r r' out out' hle h
    simp only [inflateCodes] at h
    exact inflateCodesStep_size r litH distH out cap
      (fun r out => inflateCodes r litH distH out cap f)
      (by intro r out out' r' hle' h'; exact ih r r' out out' hle' h')
      out' r' h hle

theorem decodeDynamic_size_le {r r' : IBit} {cap fuel : Nat} {out' : Array UInt8}
    (h : decodeDynamic r cap fuel = some (out', r')) :
    out'.size ≤ cap := by
  unfold decodeDynamic at h
  cases hdr : decodeDynamicHeader r cap fuel with
  | none => simp [hdr] at h
  | some p =>
    rcases p with ⟨litH, distH, r2⟩
    simp only [hdr, Option.some.injEq] at h
    exact inflateCodes_size_le litH distH cap fuel r2 r' #[] out' (Nat.zero_le _) h





theorem decodeBlocksStep_size (r : IBit) (out : Array UInt8) (cap fuel : Nat)
    (recur : IBit → Array UInt8 → Option (Array UInt8))
    (hrecur : ∀ (r : IBit) (out out' : Array UInt8),
      out.size ≤ cap → recur r out = some out' → out'.size ≤ cap)
    (out' : Array UInt8)
    (h : decodeBlocksStep r out cap fuel recur = some out')
    (hle : out.size ≤ cap) : out'.size ≤ cap := by
  unfold decodeBlocksStep at h
  cases hb1 : r.bits 1 with
  | none => simp [hb1] at h
  | some p1 =>
    rcases p1 with ⟨bfinal, r1⟩
    simp only [hb1] at h
    cases hb2 : r1.bits 2 with
    | none => simp [hb2] at h
    | some p2 =>
      rcases p2 with ⟨btype, r2⟩
      simp only [hb2] at h
      by_cases h0 : (btype == 0) = true
      · simp only [h0, ↓reduceIte] at h
        cases hs : decodeStored r2 out cap fuel with
        | none => simp [hs] at h
        | some ps =>
          rcases ps with ⟨out1, r3⟩
          simp only [hs] at h
          by_cases hf : (bfinal == 1) = true
          · simp only [hf, ↓reduceIte] at h
            cases h
            exact decodeStored_size_le hs
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
            exact hrecur r3 out1 out' (decodeStored_size_le hs) h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : (btype == 1) = true
        · simp only [h1, ↓reduceIte] at h
          cases hi : inflateCodes r2 fixedLitH fixedDistH out cap fuel with
          | none => simp [hi] at h
          | some pi =>
            rcases pi with ⟨out1, r3⟩
            simp only [hi] at h
            by_cases hf : (bfinal == 1) = true
            · simp only [hf, ↓reduceIte] at h
              simp only [Option.some.injEq] at h
              subst h
              exact inflateCodes_size_le fixedLitH fixedDistH cap fuel r2 r3 out out1 hle hi
            · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
              exact hrecur r3 out1 out'
                (inflateCodes_size_le fixedLitH fixedDistH cap fuel r2 r3 out out1 hle hi) h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (btype == 2) = true
          · simp only [h2, ↓reduceIte] at h
            cases hd : decodeDynamic r2 cap fuel with
            | none => simp [hd] at h
            | some pd =>
              rcases pd with ⟨out1, r3⟩
              simp only [hd] at h
              by_cases hf : (bfinal == 1) = true
              · simp only [hf, ↓reduceIte] at h
                cases h
                exact decodeDynamic_size_le hd
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
                exact hrecur r3 out1 out' (decodeDynamic_size_le hd) h
          · simp [h2] at h

theorem decodeBlocks_size_le (cap : Nat) :
    ∀ (fuel : Nat) (r : IBit) (out out' : Array UInt8),
      out.size ≤ cap → decodeBlocks r out cap fuel = some out' → out'.size ≤ cap := by
  intro fuel
  induction fuel with
  | zero =>
    intro r out out' hle h
    simp [decodeBlocks] at h
  | succ f ih =>
    intro r out out' hle h
    simp only [decodeBlocks] at h
    exact decodeBlocksStep_size r out cap f
      (fun r out => decodeBlocks r out cap f)
      (by intro r out out' hle' h'; exact ih r out out' hle' h')
      out' h hle




private theorem option_none_eq_some_false {α : Type} {a : α}
    (h : (none : Option α) = some a) : False := by
  cases h

theorem inflateZlib_size_le {input : ByteArray} {cap : Nat} {out : Array UInt8}
    (h : inflateZlib input cap = some out) :
    out.size ≤ cap := by
  unfold inflateZlib at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · cases hd : decodeBlocks { data := input.extract 2 (input.size - 4), pos := 0 }
          #[] cap ((input.extract 2 (input.size - 4)).size * 8 + cap + 64) with
      | none =>
        rw [hd] at h
        exact (option_none_eq_some_false h).elim
      | some out1 =>
        rw [hd] at h
        by_cases had : (adler32 { data := out1 } ==
            ((input[input.size - 4]!.toUInt32 <<< 24) |||
              (input[input.size - 3]!.toUInt32 <<< 16) |||
              (input[input.size - 2]!.toUInt32 <<< 8) |||
              input[input.size - 1]!.toUInt32)) = true
        · simp only [had, if_true] at h
          simp only [Option.some.injEq] at h
          subst h
          exact decodeBlocks_size_le cap ((input.extract 2 (input.size - 4)).size * 8 + cap + 64)
            { data := input.extract 2 (input.size - 4), pos := 0 } #[] out1
            (Nat.zero_le _) hd
        · simp only [had, if_false] at h
          exact (option_none_eq_some_false h).elim


end Dng
