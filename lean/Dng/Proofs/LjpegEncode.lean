import Dng.Encode.Ljpeg
import Dng.Proofs.LjpegEntropy

/-!
# The encoder's bytes hold its bits (M3)

`packBytes` packs the encoder's bit list MSB-first (1-padded); the decoder
reads bits back with `bitAt`.  `bitAt_packBytes` shows every bit position
reads back the encoder's bit (or the 1 fill bit past the end).
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem bitsToNat_foldl (l : List Bool) : ∀ acc,
    l.foldl (fun a b => a * 2 + (if b then 1 else 0)) acc = acc * 2 ^ l.length + bitsToNat l := by
  induction l with
  | nil => intro acc; simp [bitsToNat]
  | cons b l ih =>
    intro acc
    simp only [List.foldl_cons, bitsToNat, List.length_cons]
    rw [ih, ih (0 * 2 + _), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ l.length), Nat.add_assoc]

theorem bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = (if b then 1 else 0) * 2 ^ l.length + bitsToNat l := by
  unfold bitsToNat
  rw [List.foldl_cons, bitsToNat_foldl]
  simp [bitsToNat]

theorem bitsToNat_lt : ∀ (l : List Bool), bitsToNat l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    rw [bitsToNat_cons, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- Bit `i` (MSB first) of `bitsToNat l` is `l[i]`. -/
theorem bitsToNat_bit : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
    (bitsToNat l >>> (l.length - 1 - i)) &&& 1 = (if l[i] then 1 else 0) := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons b l ih =>
    intro i hi
    rw [bitsToNat_cons, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hv := bitsToNat_lt l
    simp only [List.length_cons] at hi ⊢
    cases i with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
      have hp : 0 < 2 ^ l.length := Nat.two_pow_pos _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hv, Nat.zero_add]
      split <;> rfl
    | succ i =>
      have hi' : i < l.length := by omega
      simp only [List.getElem_cons_succ]
      rw [← ih i hi', Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have hs : l.length + 1 - 1 - (i + 1) = l.length - 1 - i := by omega
      rw [hs]
      have hk : l.length = (l.length - 1 - i) + (i + 1) := by omega
      generalize hsft : l.length - 1 - i = sft at hk
      have hp : 0 < 2 ^ sft := Nat.two_pow_pos _
      have hsplit : (if b = true then 1 else 0) * 2 ^ l.length =
          ((if b = true then 1 else 0) * 2 ^ i * 2) * 2 ^ sft := by
        rw [hk, Nat.pow_add, Nat.pow_succ]; simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right]

theorem packByte_lt (bits : List Bool) (j : Nat) : packByte bits j < 256 := by
  have := bitsToNat_lt ((List.range 8).map (fun i => padBit bits (8 * j + i)))
  simpa [packByte] using this

/-- **Packing.** Reading bit `p` of the packed bytes returns the encoder's
bit `p` (1 past the end of the bit list). -/
theorem bitAt_packBytes (bits : List Bool) (p : Nat)
    (hp : p / 8 < (bits.length + 7) / 8) :
    bitAt ⟨(packBytes bits).toArray⟩ p = (if padBit bits p then 1 else 0) := by
  unfold bitAt
  have hlen : p / 8 < (packBytes bits).length := by simpa [packBytes] using hp
  have hidx : (⟨(packBytes bits).toArray⟩ : ByteArray)[p / 8]! =
      UInt8.ofNat (packByte bits (p / 8)) := by
    rw [getElem!_pos (⟨(packBytes bits).toArray⟩ : ByteArray) (p / 8)
      (by simpa [ByteArray.size] using hlen)]
    show (packBytes bits)[p / 8] = _
    simp [packBytes]
  rw [hidx, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (packByte_lt bits (p / 8))]
  unfold packByte
  have hl : ((List.range 8).map (fun i => padBit bits (8 * (p / 8) + i))).length = 8 := by simp
  have hm : p % 8 < 8 := Nat.mod_lt _ (by omega)
  have := bitsToNat_bit ((List.range 8).map (fun i => padBit bits (8 * (p / 8) + i))) (p % 8)
    (by rw [hl]; exact hm)
  simp only [List.length_map, List.length_range, List.getElem_map,
    List.getElem_range] at this
  rw [show 7 - p % 8 = 8 - 1 - p % 8 by omega, this]
  simp [show 8 * (p / 8) + p % 8 = p by omega]

/-! ## Destuffing -/

theorem stuffBytes_length_ge (bs : List UInt8) : bs.length ≤ (stuffBytes bs).length := by
  induction bs with
  | nil => simp [stuffBytes]
  | cons b bs ih => unfold stuffBytes; split <;> simp <;> omega

theorem push_append_toArray (acc : ByteArray) (b : UInt8) (l : List UInt8) :
    acc.push b ++ (⟨l.toArray⟩ : ByteArray) = acc ++ ⟨(b :: l).toArray⟩ := by
  apply ByteArray.ext
  simp [ByteArray.push, ByteArray.append, ByteArray.copySlice]

/-- **Destuffing.** If the buffer holds `stuffBytes bs` followed by the EOI
marker at `pos`, the decoder's entropy-segment reader recovers exactly `bs`
(appended to `acc`), given enough fuel. -/
theorem entropyStream_go_stuffed (d : ByteArray) :
    ∀ (bs : List UInt8) (pos : Nat) (acc : ByteArray) (fuel : Nat),
      (∀ i, (hi : i < (stuffBytes bs ++ [0xFF, 0xD9]).length) →
        pos + i < d.size ∧ d[pos + i]! = (stuffBytes bs ++ [0xFF, 0xD9])[i]) →
      bs.length < fuel →
      entropyStream.go d pos acc fuel = some (acc ++ ⟨bs.toArray⟩) := by
  intro bs
  induction bs with
  | nil =>
    intro pos acc fuel hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h0 := hd 0 (by simp [stuffBytes])
    have h1 := hd 1 (by simp [stuffBytes])
    simp only [stuffBytes, List.nil_append, Nat.add_zero, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1
    rw [entropyStream.go]
    simp only [show ¬ pos ≥ d.size by omega, if_false, h0.2]
    simp only [UInt8.toNat_ofNat, bne_self_eq_false, Bool.false_eq_true, if_false]
    rw [entropyStream.go.skipFill]
    · simp only [show pos + 1 < d.size by omega, h1.2]

      simp [h1.2, show ¬ pos + 1 ≥ d.size by omega]
      exact (ByteArray.append_empty (b := acc)).symm
  | cons b bs ih =>
    intro pos acc fuel hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    by_cases hb : b = 0xFF
    · subst hb
      have h0 := hd 0 (by simp [stuffBytes])
      have h1 := hd 1 (by simp [stuffBytes])
      simp only [stuffBytes, beq_self_eq_true, if_true, List.cons_append, Nat.add_zero,
        List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
      have hsk : entropyStream.go.skipFill d (pos + 1) (d.size + 1) = pos + 1 := by
        rw [entropyStream.go.skipFill]; simp [h1.2]
      rw [entropyStream.go]
      simp [h0.2, show ¬ pos ≥ d.size by omega, hsk, h1.2, show pos + 1 < d.size by omega]
      have h1' : d[pos + 1]'h1.1 = 0 := by rw [← getElem!_pos d (pos + 1) h1.1]; exact h1.2
      rw [ih (pos + 1 + 1) (acc.push 0xFF) f ?_ (by simp at hf; omega), push_append_toArray]
      · simp [h1']
      intro i hi
      have := hd (i + 2) (by simp [stuffBytes] at hi ⊢; omega)
      simp only [stuffBytes, beq_self_eq_true, if_true, List.cons_append,
        List.getElem_cons_succ] at this
      rw [show pos + 1 + 1 + i = pos + (i + 2) by omega]
      exact this
    · have h0 := hd 0 (by simp [stuffBytes])
      have hbf : (b == 0xFF) = false := by simp [hb]
      simp only [stuffBytes, hbf, Bool.false_eq_true, if_false, List.cons_append, Nat.add_zero,
        List.getElem_cons_zero] at h0
      have hbn : b.toNat ≠ 255 := by
        intro h; apply hb; exact UInt8.toNat_inj.mp (by simpa using h)
      rw [entropyStream.go]
      simp [h0.2, show ¬ pos ≥ d.size by omega, hbn]
      rw [ih (pos + 1) (acc.push b) f ?_ (by simp at hf; omega), push_append_toArray]
      intro i hi
      have := hd (i + 1) (by simp [stuffBytes, hbf] at hi ⊢; omega)
      simp only [stuffBytes, hbf, Bool.false_eq_true, if_false, List.cons_append,
        List.getElem_cons_succ] at this
      rw [show pos + 1 + i = pos + (i + 1) by omega]
      exact this

/-! ## The fixed table -/

theorem encTable_lookup_none (l c : Nat) (hl : l ≠ 5) : huffLookup encTable l c = none := by
  unfold huffLookup encTable
  rw [List.find?_eq_none]
  intro e he
  simp at he
  obtain ⟨i, _, rfl⟩ := he
  simp [Ne.symm hl]

theorem find_range_eq (c : Nat) : ∀ n, c < n → (List.range n).find? (fun i => i == c) = some c := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.find?_append]
    by_cases hc : c < n
    · rw [ih hc]; rfl
    · have : c = n := by omega
      subst this
      have : (List.range c).find? (fun i => i == c) = none := by
        rw [List.find?_eq_none]; intro x hx; simp at hx; simp; omega
      rw [this]; simp

theorem encTable_lookup_hit (c : Nat) (hc : c < 17) :
    huffLookup encTable 5 c = some (5, c, c) := by
  unfold huffLookup encTable
  simp only [Array.toList_map, List.find?_map]
  have : ((fun (e : Nat × Nat × Nat) => e.1 == 5 && e.2.1 == c) ∘ fun i => (5, i, i)) =
      (fun i => i == c) := by funext i; simp
  rw [this, find_range_eq c 17 hc]
  rfl

/-! ## Reading bit slices of the packed stream -/

theorem bitsVal_packBytes (B : List Bool) :
    ∀ k p, p + k ≤ B.length →
      bitsVal ⟨(packBytes B).toArray⟩ p k =
        bitsToNat ((List.range k).map (fun i => padBit B (p + i))) := by
  intro k
  induction k with
  | zero => intro p _; simp [bitsVal, bitsToNat]
  | succ k ih =>
    intro p hk
    rw [bitsVal, ih (p + 1) (by omega), List.range_succ_eq_map, List.map_cons,
      List.map_map, bitsToNat_cons, bitAt_packBytes B p (by omega)]
    simp only [Nat.add_zero, List.length_map, List.length_range]
    congr 2
    apply List.map_congr_left
    intro i _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]

theorem bitsToNat_natBitsMSB (v : Nat) : ∀ n, bitsToNat (natBitsMSB v n) = v % 2 ^ n := by
  intro n
  induction n with
  | zero => simp [natBitsMSB, bitsToNat, Nat.mod_one]
  | succ n ih =>
    have hsplit : natBitsMSB v (n + 1) = v.testBit n :: natBitsMSB v n := by
      unfold natBitsMSB
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp at hi
      simp [Function.comp]
      congr 1
      omega
    rw [hsplit, bitsToNat_cons, ih]
    have hlen : (natBitsMSB v n).length = n := by simp [natBitsMSB]
    rw [hlen, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    generalize hq : v / 2 ^ n % 2 = q
    have hq2 : q < 2 := by rw [← hq]; exact Nat.mod_lt _ (by omega)
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> simp <;> omega

/-! ## The encoder's stream satisfies `StreamHolds` -/

theorem padBit_slice (B x : List Bool) (p : Nat)
    (h : ∀ i, (hi : i < x.length) → B[p + i]? = some x[i]) :
    (List.range x.length).map (fun i => padBit B (p + i)) = x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, padBit, List.getD_eq_getElem?_getD]
    rw [h i h2]
    rfl

theorem encResidualBits_eq (r : Int) :
    encResidualBits r = natBitsMSB (ssssCat r) 5 ++ natBitsMSB (ssssBits r) (ssssCat r) := rfl

theorem natBitsMSB_length (v n : Nat) : (natBitsMSB v n).length = n := by simp [natBitsMSB]

/-- **The encoder's bits decode back.** If the bit list `B` holds, from bit
`p`, the encoder's codes for the residuals `rs` (each in the signed 16-bit
range), then the packed stream satisfies `StreamHolds encTable` for `rs`, so
(`ljpegDiffs_of_stream`) the decoder's entropy layer returns exactly `rs`. -/
theorem streamHolds_encode (B : List Bool) :
    ∀ (rs : List Int) (p : Nat),
      (∀ r ∈ rs, -32768 ≤ r ∧ r < 32768) →
      (∀ i, (hi : i < (rs.flatMap encResidualBits).length) →
        B[p + i]? = some (rs.flatMap encResidualBits)[i]) →
      p + (rs.flatMap encResidualBits).length ≤ B.length →
      StreamHolds encTable ⟨(packBytes B).toArray⟩ p rs
        (p + (rs.flatMap encResidualBits).length) := by
  intro rs
  induction rs with
  | nil => intro p _ _ _; simp [StreamHolds]
  | cons r rs ih =>
    intro p hrange hB hlen
    obtain ⟨hlo, hhi⟩ := hrange r (by simp)
    obtain ⟨_, hcat16, hbits⟩ := extendSign_ssss r hlo hhi
    have hx : (r :: rs).flatMap encResidualBits =
        natBitsMSB (ssssCat r) 5 ++ natBitsMSB (ssssBits r) (ssssCat r) ++
          rs.flatMap encResidualBits := by
      simp [List.flatMap_cons, encResidualBits_eq, List.append_assoc]
    rw [hx] at hB hlen ⊢
    simp only [List.length_append, natBitsMSB_length] at hB hlen ⊢
    have hsize : ∀ q, q < B.length →
        q / 8 < (⟨(packBytes B).toArray⟩ : ByteArray).size := by
      intro q hq
      show q / 8 < (packBytes B).toArray.size
      simp [packBytes]; omega
    -- code slice
    have hcode : bitsVal ⟨(packBytes B).toArray⟩ p 5 = ssssCat r := by
      rw [bitsVal_packBytes B 5 p (by omega)]
      have := padBit_slice B (natBitsMSB (ssssCat r) 5) p (fun i hi => by
        have h := hB i (by simp [natBitsMSB_length] at hi ⊢; omega)
        rw [h]; congr 1
        simp [List.getElem_append, natBitsMSB_length, show i < 5 by simpa [natBitsMSB_length] using hi])
      rw [natBitsMSB_length] at this
      rw [this, bitsToNat_natBitsMSB]
      exact Nat.mod_eq_of_lt (by omega)
    have hval : bitsVal ⟨(packBytes B).toArray⟩ (p + 5) (ssssCat r) = ssssBits r := by
      rw [bitsVal_packBytes B (ssssCat r) (p + 5) (by omega)]
      have := padBit_slice B (natBitsMSB (ssssBits r) (ssssCat r)) (p + 5) (fun i hi => by
        have h := hB (5 + i) (by simp [natBitsMSB_length] at hi ⊢; omega)
        rw [show p + 5 + i = p + (5 + i) by omega, h]; congr 1
        have hi' : i < ssssCat r := by simpa [natBitsMSB_length] using hi
        simp [List.getElem_append, natBitsMSB_length, hi'])
      rw [natBitsMSB_length] at this
      rw [this, bitsToNat_natBitsMSB]
      exact Nat.mod_eq_of_lt hbits
    refine ⟨5, ⟨⟨by omega, by omega, fun i hi => hsize _ (by omega), ?_, ?_⟩,
      fun i hi => hsize _ (by omega), hval, hlo, hhi⟩, ?_⟩
    · intro l hl hl5
      exact encTable_lookup_none l _ (by omega)
    · exact ⟨(5, ssssCat r, ssssCat r), by rw [hcode]; exact encTable_lookup_hit _ (by omega), rfl⟩
    · have := ih (p + 5 + ssssCat r) (fun r' hr' => hrange r' (by simp [hr']))
        (fun i hi => by
          have h := hB (5 + ssssCat r + i) (by omega)
          rw [show p + 5 + ssssCat r + i = p + (5 + ssssCat r + i) by omega, h]
          congr 1
          simp only [List.getElem_append, natBitsMSB_length, List.length_append]
          simp only [show 5 + ssssCat r + i - (5 + ssssCat r) = i by omega]
          rw [dif_neg (by omega)])
        (by omega)
      rw [show p + (5 + ssssCat r + (rs.flatMap encResidualBits).length) =
        p + 5 + ssssCat r + (rs.flatMap encResidualBits).length by omega]
      exact this

/-! ## Capstones -/

/-- **Encoder -> decoder scan round trip.** The decoder's own scan loop
(`forIn … ljpegStep`, as run by `ljpegDecodeSingle`), reading the bytes
`packBytes` produced from the encoder's bit list with the encoder's table,
reconstructs every 16-bit sample of `orig` and consumes exactly the encoded
bits. -/
theorem ljpeg_encode_decode_scan (w : Nat) (info : JpegInfo) (orig : Array Nat)
    (hw : 0 < w) (hval : ∀ i, i < orig.size → orig[i]! < 65536)
    (smp : Array Nat) (out : Array UInt8) (hsz : smp.size = orig.size) :
    let B := ((List.range orig.size).map (ljpegResidual w info orig)).flatMap encResidualBits
    ∃ out', forIn (List.range orig.size) (smp, out, 0)
        (fun idx s => ljpegStep w info encTable ⟨(packBytes B).toArray⟩ idx s) =
        some (orig, out', B.length) := by
  intro B
  have hs := streamHolds_encode B ((List.range orig.size).map (ljpegResidual w info orig)) 0
    (by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      exact ljpegResidual_range w info orig i)
    (fun i hi => by simp [B, List.getElem?_eq_getElem hi])
    (by simp [B])
  simp only [Nat.zero_add] at hs
  exact ljpeg_roundtrip w info encTable _ orig hw hval B.length hs smp out hsz

/-- **Entropy segment recovery.** For an encoded stream `header ++
stuffBytes P ++ EOI`, the decoder's entropy-segment reader started at the end
of the header returns exactly the packed bytes `P` (all byte stuffing undone). -/
theorem entropyStream_encoded (H P : List UInt8) :
    entropyStream ⟨(H ++ stuffBytes P ++ [0xFF, 0xD9]).toArray⟩ H.length =
      some ⟨P.toArray⟩ := by
  unfold entropyStream
  have hsz : (⟨(H ++ stuffBytes P ++ [0xFF, 0xD9]).toArray⟩ : ByteArray).size =
      H.length + (stuffBytes P).length + 2 := by
    show (H ++ stuffBytes P ++ [0xFF, 0xD9]).toArray.size = _
    simp [Nat.add_assoc]
  rw [if_neg (by rw [hsz]; omega)]
  have := entropyStream_go_stuffed ⟨(H ++ stuffBytes P ++ [0xFF, 0xD9]).toArray⟩ P H.length
    ByteArray.empty (H.length + (stuffBytes P).length + 2 + 1)
    (fun i hi => by
      simp only [List.length_append] at hi
      refine ⟨by rw [hsz]; simp at hi; omega, ?_⟩
      rw [getElem!_pos _ (H.length + i) (by rw [hsz]; simp at hi; omega)]
      show (H ++ stuffBytes P ++ [0xFF, 0xD9])[H.length + i]'(by simp at hi ⊢; omega) = _
      simp [List.getElem_append])
    (by have := stuffBytes_length_ge P; omega)
  rw [hsz]
  rw [this]
  congr 1

end Dng
