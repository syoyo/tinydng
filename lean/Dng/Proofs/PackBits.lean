import Dng.Codec.PackBits

/-!
# PackBits decoder properties (P2)

Size/bound lemmas for the top-level `packbitsDecodeGo` helper.
-/

namespace Dng

theorem foldl_push_const_size (l : List Nat) (out : Array UInt8) (v : UInt8) :
    (l.foldl (fun out _ => out.push v) out).size = out.size + l.length := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons]

theorem foldl_push_get_size (l : List Nat) (out : Array UInt8) (input : ByteArray) (ip1 : Nat) :
    (l.foldl (fun out k => out.push (input.get! (ip1 + k))) out).size = out.size + l.length := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons]

/-- Every successful PackBits step preserves `out.size ≤ outCap` and grows `out` monotonically. -/
theorem foldl_push_get_content (l : List Nat) (out : Array UInt8) (input : ByteArray)
    (ip1 : Nat) :
    (l.foldl (fun out k => out.push (input.get! (ip1 + k))) out).toList =
      out.toList ++ l.map (fun k => input.get! (ip1 + k)) := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, List.append_assoc]

theorem foldl_push_const_content (l : List Nat) (out : Array UInt8) (v : UInt8) :
    (l.foldl (fun out _ => out.push v) out).toList = out.toList ++ l.map (fun _ => v) := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, List.append_assoc]


theorem packbitsDecodeGo_size_le (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      out.size ≤ outCap →
      packbitsDecodeGo input outCap fuel ip out = some out' →
      out.size ≤ out'.size ∧ out'.size ≤ outCap := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' hcap h
    simp [packbitsDecodeGo] at h
    subst h
    exact ⟨Nat.le_refl _, hcap⟩
  | succ f ih =>
    intro ip out out' hcap h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            have hle_cap : out.size + ((((input.get! ip).toNat : Int) - 256).toNat + 1) ≤ outCap := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard; omega
            have hsz1 : ((List.range ((((input.get! ip).toNat : Int) - 256).toNat + 1)).foldl
                (fun out k => out.push (input.get! (ip + 1 + k))) out).size =
                out.size + ((((input.get! ip).toNat : Int) - 256).toNat + 1) := by
              rw [foldl_push_get_size, List.length_range]
            have ⟨hmono, hres⟩ := ih _ _ out' (by omega) h
            exact ⟨by omega, hres⟩
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            exact ih _ out out' hcap h
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              have hle_cap : out.size + (1 - (((input.get! ip).toNat : Int) - 256)).toNat ≤ outCap := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard; omega
              have hsz1 : ((List.range (1 - (((input.get! ip).toNat : Int) - 256)).toNat).foldl
                  (fun out _ => out.push (input.get! (ip + 1))) out).size =
                  out.size + (1 - (((input.get! ip).toNat : Int) - 256)).toNat := by
                rw [foldl_push_const_size, List.length_range]
              have ⟨hmono, hres⟩ := ih _ _ out' (by omega) h
              exact ⟨by omega, hres⟩
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        by_cases hn : ((input.get! ip).toNat : Int) ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            have hle_cap : out.size + (((input.get! ip).toNat : Int).toNat + 1) ≤ outCap := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard; omega
            have hsz1 : ((List.range (((input.get! ip).toNat : Int).toNat + 1)).foldl
                (fun out k => out.push (input.get! (ip + 1 + k))) out).size =
                out.size + (((input.get! ip).toNat : Int).toNat + 1) := by
              rw [foldl_push_get_size, List.length_range]
            have ⟨hmono, hres⟩ := ih _ _ out' (by omega) h
            exact ⟨by omega, hres⟩
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, hcap⟩

/-- `packbitsDecode` never produces more than `outCap` bytes. -/
theorem packbitsDecode_size_le {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    out.size ≤ outCap := by
  exact (packbitsDecodeGo_size_le input outCap (input.size + 1) 0 #[] out (Nat.zero_le _) h).2

/-- The PackBits decoder only appends to its output buffer. -/
theorem packbitsDecodeGo_prefix (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      packbitsDecodeGo input outCap fuel ip out = some out' →
      ∃ l, out'.toList = out.toList ++ l := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' h
    simp [packbitsDecodeGo] at h
    subst h
    exact ⟨[], by simp⟩
  | succ f ih =>
    intro ip out out' h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨l, hl⟩ := ih _ _ out' h
            exact ⟨_, by rw [hl, foldl_push_get_content, List.append_assoc]⟩
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            exact ih _ out out' h
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              obtain ⟨l, hl⟩ := ih _ _ out' h
              exact ⟨_, by rw [hl, foldl_push_const_content, List.append_assoc]⟩
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        by_cases hn : ((input.get! ip).toNat : Int) ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨l, hl⟩ := ih _ _ out' h
            exact ⟨_, by rw [hl, foldl_push_get_content, List.append_assoc]⟩
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp⟩


/-- The PackBits decoder emits only bytes already in its buffer or bytes of
the input. -/
theorem packbitsDecodeGo_mem (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      packbitsDecodeGo input outCap fuel ip out = some out' →
      ∀ v ∈ out'.toList, v ∈ out.toList ∨ ∃ j, j < input.size ∧ input.get! j = v := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' h
    simp [packbitsDecodeGo] at h
    subst h
    exact fun v hv => Or.inl hv
  | succ f ih =>
    intro ip out out' h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            have hg : ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1) ≤
                input.size := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
              omega
            intro v hv
            rcases ih _ _ out' h v hv with hv' | hv'
            · rw [foldl_push_get_content] at hv'
              rw [List.mem_append] at hv'
              rcases hv' with hv' | hv'
              · exact Or.inl hv'
              · rw [List.mem_map] at hv'
                obtain ⟨kk, hk, rfl⟩ := hv'
                exact Or.inr ⟨ip + 1 + kk, by rw [List.mem_range] at hk; omega, rfl⟩
            · exact Or.inr hv'
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            exact ih _ out out' h
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              have hg : ip + 1 < input.size := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
                omega
              intro v hv
              rcases ih _ _ out' h v hv with hv' | hv'
              · rw [foldl_push_const_content] at hv'
                rw [List.mem_append] at hv'
                rcases hv' with hv' | hv'
                · exact Or.inl hv'
                · rw [List.mem_map] at hv'
                  obtain ⟨kk, hk, rfl⟩ := hv'
                  exact Or.inr ⟨ip + 1, hg, rfl⟩
              · exact Or.inr hv'
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        by_cases hn : ((input.get! ip).toNat : Int) ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            have hg : ip + 1 + (((input.get! ip).toNat : Int).toNat + 1) ≤ input.size := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
              omega
            intro v hv
            rcases ih _ _ out' h v hv with hv' | hv'
            · rw [foldl_push_get_content] at hv'
              rw [List.mem_append] at hv'
              rcases hv' with hv' | hv'
              · exact Or.inl hv'
              · rw [List.mem_map] at hv'
                obtain ⟨kk, hk, rfl⟩ := hv'
                exact Or.inr ⟨ip + 1 + kk, by rw [List.mem_range] at hk; omega, rfl⟩
            · exact Or.inr hv'
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact fun v hv => Or.inl hv


/-- A literal packet's bytes are the corresponding slice of the input data. -/
theorem literal_chunk_eq (input : ByteArray) (ip cnt : Nat)
    (h : ip + 1 + cnt ≤ input.data.toList.length) :
    (List.range cnt).map (fun k => input.get! (ip + 1 + k)) =
      (input.data.toList.drop (ip + 1)).take cnt := by
  have hlen : ((List.range cnt).map (fun k => input.get! (ip + 1 + k))).length =
      ((input.data.toList.drop (ip + 1)).take cnt).length := by
    rw [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  refine List.ext_getElem hlen (fun k h1 h2 => ?_)
  have hk : k < cnt := by
    rw [List.length_map, List.length_range] at h1
    exact h1
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  have h3 : ip + 1 + k < input.data.toList.length := by omega
  have h4 : input.get! (ip + 1 + k) = input.data.toList[ip + 1 + k]! := by
    show input.data[ip + 1 + k]! = input.data.toList[ip + 1 + k]!
    rw [Array.getElem!_toList]
  rw [h4]
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3]


/-- Mapping a constant over a range is a replicate. -/
theorem range_map_const (n : Nat) (v : UInt8) :
    (List.range n).map (fun _ => v) = List.replicate n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih]
    simp [List.replicate_succ']

/-- Appending respects prefixes on the right. -/
theorem append_of_prefix {α : Type} {m m' : List α} (h : m <+: m') (l : List α) :
    l ++ m <+: l ++ m' := by
  obtain ⟨l', hl⟩ := h
  exact ⟨l', by simp [hl, List.append_assoc]⟩

/-- Declarative PackBits expansion of a byte stream. -/
def packbitsSpec : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    let n : Int := (b.toNat : Int) - (if b.toNat ≥ 128 then 256 else 0)
    if n ≥ 0 then
      rest.take (n.toNat + 1) ++ packbitsSpec (rest.drop (n.toNat + 1))
    else if b.toNat == 128 then packbitsSpec rest
    else match rest with
      | v :: rest' => List.replicate (1 - n).toNat v ++ packbitsSpec rest'
      | [] => []
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_drop]
    omega


/-- Reference PackBits expansion (no capacity bound; truncates on bad input). -/
def packbitsRef (input : ByteArray) : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, ip =>
    if ip < input.size then
      if ((input.get! ip).toNat : Int) - (if (input.get! ip).toNat ≥ 128 then 256 else 0) ≥ 0 then
        if ip + 1 + ((((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0)).toNat + 1) > input.size then []
        else (List.range ((((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0)).toNat + 1)).map
            (fun k => input.get! (ip + 1 + k)) ++
          packbitsRef input fuel (ip + 1 + ((((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0)).toNat + 1))
      else if (input.get! ip).toNat == 128 then packbitsRef input fuel (ip + 1)
      else
        if ip + 1 >= input.size then []
        else List.replicate ((1 - (((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0))).toNat) (input.get! (ip + 1)) ++
          packbitsRef input fuel (ip + 2)
    else []


/-- The decoder refines the reference expansion: whatever it emits is a
prefix of `packbitsRef`. -/
theorem packbitsDecodeGo_spec (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      packbitsDecodeGo input outCap fuel ip out = some out' →
      ∃ l, out'.toList = out.toList ++ l ∧ l <+: packbitsRef input fuel ip := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' h
    simp [packbitsDecodeGo] at h
    subst h
    exact ⟨[], by simp, List.nil_prefix⟩
  | succ f ih =>
    intro ip out out' h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            have hg : ¬ (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1) >
                input.size) := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
              exact hguard.1
            obtain ⟨l, hl, hpre⟩ := ih _ _ out' h
            unfold packbitsRef
            rw [if_pos hip, if_pos h128, if_pos hn, if_neg hg]
            exact ⟨_, by
              rw [hl, foldl_push_get_content]
              exact List.append_assoc _ _ _, append_of_prefix hpre _⟩
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            obtain ⟨l, hl, hpre⟩ := ih _ out out' h
            exact ⟨l, hl, by
              unfold packbitsRef
              rwa [if_pos hip, if_pos h128, if_neg hn, if_pos hnoop]⟩
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              have hg : ¬ (ip + 1 ≥ input.size) := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
                omega
              obtain ⟨l, hl, hpre⟩ := ih _ _ out' h
              unfold packbitsRef
              rw [if_pos hip, if_pos h128, if_neg hn, if_neg hnoop, if_neg hg]
              exact ⟨_, by
                rw [hl, foldl_push_const_content, range_map_const]
                exact List.append_assoc _ _ _, append_of_prefix hpre _⟩
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        rw [if_pos (by omega : ((input.get! ip).toNat : Int) ≥ 0)] at h
        split at h
        · contradiction
        · rename_i hguard
          have hg : ¬ (ip + 1 + (((input.get! ip).toNat : Int).toNat + 1) > input.size) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
            exact hguard.1
          obtain ⟨l, hl, hpre⟩ := ih _ _ out' h
          unfold packbitsRef
          rw [if_pos hip, if_neg h128]
          simp only [Int.sub_zero]
          rw [if_pos (by omega : ((input.get! ip).toNat : Int) ≥ 0), if_neg hg]
          exact ⟨_, by
            rw [hl, foldl_push_get_content]
            exact List.append_assoc _ _ _, append_of_prefix hpre _⟩
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      unfold packbitsRef
      rw [if_neg hip]
      exact ⟨[], by simp, List.nil_prefix⟩


/-- The public PackBits decoder's output is a prefix of the reference expansion. -/
theorem packbitsDecode_spec {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ l, out.toList = l ∧ l <+: packbitsRef input (input.size + 1) 0 := by
  rw [packbitsDecode] at h
  obtain ⟨l, hl, hpre⟩ := packbitsDecodeGo_spec input outCap _ 0 #[] out h
  exact ⟨l, by simpa using hl, hpre⟩

/-- Every byte emitted by the public PackBits decoder is an input byte. -/
theorem packbitsDecode_mem {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) (v : UInt8) (hv : v ∈ out.toList) :
    ∃ j, j < input.size ∧ input.get! j = v := by
  unfold packbitsDecode at h
  rcases packbitsDecodeGo_mem input outCap _ 0 #[] out h v hv with hv' | hv'
  · simp at hv'
  · exact hv'




/-- The bytes one PackBits packet contributes, as a function of its start
position (no capacity or truncation guards). -/
def packbitsPacket (input : ByteArray) (ip : Nat) : List UInt8 :=
  if ip < input.size then
    let b := input.get! ip
    let n : Int := (b.toNat : Int) - (if b.toNat ≥ 128 then 256 else 0)
    if n ≥ 0 then (List.range (n.toNat + 1)).map (fun k => input.get! (ip + 1 + k))
    else if b.toNat == 128 then []
    else List.replicate (1 - n).toNat (input.get! (ip + 1))
  else []

/-- One chunk of PackBits output is exactly the emission of the packet that
starts at input position `ip`. -/
def PacketOk (input : ByteArray) (ip : Nat) (c : List UInt8) : Prop :=
  c = packbitsPacket input ip

theorem packbitsDecodeGo_chunks (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      packbitsDecodeGo input outCap fuel ip out = some out' →
      ∃ chunks : List (List UInt8 × Nat),
        out'.toList = out.toList ++ (chunks.map Prod.fst).flatten ∧
        ∀ p ∈ chunks, PacketOk input p.2 p.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' h
    simp [packbitsDecodeGo] at h
    subst h
    exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩
  | succ f ih =>
    intro ip out out' h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨chunks, hc1, hc2⟩ := ih _ _ out' h
            refine ⟨((List.range ((((input.get! ip).toNat : Int) - 256).toNat + 1)).map
                (fun k => input.get! (ip + 1 + k)), ip) :: chunks, ?_, ?_⟩
            · rw [hc1, foldl_push_get_content, List.append_assoc]; rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · simp only [PacketOk, packbitsPacket]
                rw [if_pos hip]
                simp only [h128, ↓reduceIte]
                rw [if_pos hn]
              · exact hc2 p hp
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            exact ih _ out out' h
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              obtain ⟨chunks, hc1, hc2⟩ := ih _ _ out' h
              refine ⟨(List.replicate (1 - (((input.get! ip).toNat : Int) - 256)).toNat
                  (input.get! (ip + 1)), ip) :: chunks, ?_, ?_⟩
              · rw [hc1, foldl_push_const_content, range_map_const, List.append_assoc]; rfl
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · simp only [PacketOk, packbitsPacket]
                  rw [if_pos hip]
                  simp only [h128, ↓reduceIte]
                  rw [if_neg hn, if_neg hnoop]
                · exact hc2 p hp
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        by_cases hn : ((input.get! ip).toNat : Int) ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨chunks, hc1, hc2⟩ := ih _ _ out' h
            refine ⟨((List.range (((input.get! ip).toNat : Int).toNat + 1)).map
                (fun k => input.get! (ip + 1 + k)), ip) :: chunks, ?_, ?_⟩
            · rw [hc1, foldl_push_get_content, List.append_assoc]; rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · simp only [PacketOk, packbitsPacket]
                rw [if_pos hip]
                have hn' : ((input.get! ip).toNat : Int) -
                    (if (input.get! ip).toNat ≥ 128 then 256 else 0) ≥ 0 := by
                  rw [if_neg h128]; exact hn
                rw [if_pos hn']
                simp [h128]
              · exact hc2 p hp
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩

theorem packbitsDecode_chunks {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      ∀ p ∈ chunks, PacketOk input p.2 p.1 := by
  unfold packbitsDecode at h
  obtain ⟨chunks, hc1, hc2⟩ := packbitsDecodeGo_chunks input outCap _ 0 #[] out h
  exact ⟨chunks, by simpa using hc1, hc2⟩


/-- Packet starts visited by the decoder, skipping no-op packets (which emit
no chunk), mirroring the byte cursor. -/
def packbitsTags (input : ByteArray) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, ip =>
    if ip < input.size then
      let b := input.get! ip
      let n : Int := (b.toNat : Int) - (if b.toNat ≥ 128 then 256 else 0)
      if n ≥ 0 then ip :: packbitsTags input fuel (ip + 1 + (n.toNat + 1))
      else if b.toNat == 128 then packbitsTags input fuel (ip + 1)
      else ip :: packbitsTags input fuel (ip + 2)
    else []

theorem packbitsDecodeGo_tags (input : ByteArray) (outCap : Nat) :
    ∀ (fuel ip : Nat) (out out' : Array UInt8),
      packbitsDecodeGo input outCap fuel ip out = some out' →
      ∃ chunks : List (List UInt8 × Nat),
        out'.toList = out.toList ++ (chunks.map Prod.fst).flatten ∧
        (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
        (chunks.map Prod.snd) <+: packbitsTags input fuel ip := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip out out' h
    simp [packbitsDecodeGo] at h
    subst h
    exact ⟨[], by simp, fun p hp => absurd hp (by simp), List.nil_prefix⟩
  | succ f ih =>
    intro ip out out' h
    unfold packbitsDecodeGo at h
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceDIte] at h
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte] at h
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨chunks, hc1, hc2, hcp⟩ := ih _ _ out' h
            refine ⟨((List.range ((((input.get! ip).toNat : Int) - 256).toNat + 1)).map
                (fun k => input.get! (ip + 1 + k)), ip) :: chunks, ?_, ?_, ?_⟩
            · rw [hc1, foldl_push_get_content, List.append_assoc]; rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · show (List.range ((((input.get! ip).toNat : Int) - 256).toNat + 1)).map
                    (fun k => input.get! (ip + 1 + k)) = packbitsPacket input ip
                rw [packbitsPacket]
                simp only [hip, h128, ↓reduceIte]
                rw [if_pos hn]
              · exact hc2 p hp
            · rw [List.map_cons]
              have hgoal : packbitsTags input (f + 1) ip =
                  ip :: packbitsTags input f
                    (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1)) := by
                rw [packbitsTags]
                simp only [hip, h128, ↓reduceIte]
                rw [if_pos hn]
              rw [hgoal]
              exact List.cons_prefix_cons.mpr ⟨rfl, hcp⟩
        · simp only [hn, ↓reduceIte] at h
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte] at h
            have hres := ih _ out out' h
            have hgoal : packbitsTags input (f + 1) ip = packbitsTags input f (ip + 1) := by
              rw [packbitsTags]
              simp only [hip, h128, ↓reduceIte]
              rw [if_neg hn, if_pos hnoop]
            simpa [hgoal] using hres
          · simp only [hnoop, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · contradiction
            · rename_i hguard
              obtain ⟨chunks, hc1, hc2, hcp⟩ := ih _ _ out' h
              refine ⟨(List.replicate (1 - (((input.get! ip).toNat : Int) - 256)).toNat
                  (input.get! (ip + 1)), ip) :: chunks, ?_, ?_, ?_⟩
              · rw [hc1, foldl_push_const_content, range_map_const, List.append_assoc]; rfl
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp
                · show List.replicate (1 - (((input.get! ip).toNat : Int) - 256)).toNat
                      (input.get! (ip + 1)) = packbitsPacket input ip
                  rw [packbitsPacket]
                  simp only [hip, h128, ↓reduceIte]
                  rw [if_neg hn, if_neg hnoop]
                · exact hc2 p hp
              · rw [List.map_cons]
                have hgoal : packbitsTags input (f + 1) ip =
                    ip :: packbitsTags input f (ip + 2) := by
                  rw [packbitsTags]
                  simp only [hip, h128, ↓reduceIte]
                  rw [if_neg hn, if_neg hnoop]
                rw [hgoal]
                exact List.cons_prefix_cons.mpr ⟨rfl, hcp⟩
      · simp only [h128, ↓reduceIte, Int.sub_zero] at h
        by_cases hn : ((input.get! ip).toNat : Int) ≥ 0
        · simp only [hn, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i hguard
            obtain ⟨chunks, hc1, hc2, hcp⟩ := ih _ _ out' h
            refine ⟨((List.range (((input.get! ip).toNat : Int).toNat + 1)).map
                (fun k => input.get! (ip + 1 + k)), ip) :: chunks, ?_, ?_, ?_⟩
            · rw [hc1, foldl_push_get_content, List.append_assoc]; rfl
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · show (List.range (((input.get! ip).toNat : Int).toNat + 1)).map
                    (fun k => input.get! (ip + 1 + k)) = packbitsPacket input ip
                rw [packbitsPacket]
                simp only [hip, h128, ↓reduceIte]
                rw [if_pos (by omega : ((input.get! ip).toNat : Int) - 0 ≥ 0)]
                rw [Int.sub_zero]
              · exact hc2 p hp
            · rw [List.map_cons]
              have hgoal : packbitsTags input (f + 1) ip =
                  ip :: packbitsTags input f
                    (ip + 1 + (((input.get! ip).toNat : Int).toNat + 1)) := by
                rw [packbitsTags]
                simp only [hip, h128, ↓reduceIte]
                rw [if_pos (by omega : ((input.get! ip).toNat : Int) - 0 ≥ 0)]
                rw [Int.sub_zero]
              rw [hgoal]
              exact List.cons_prefix_cons.mpr ⟨rfl, hcp⟩
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceDIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, fun p hp => absurd hp (by simp), by simp [packbitsTags, hip]⟩

theorem packbitsTags_lt (input : ByteArray) :
    ∀ (fuel ip t : Nat), t ∈ packbitsTags input fuel ip → t < input.size := by
  intro fuel
  induction fuel with
  | zero => intro ip t ht; simp [packbitsTags] at ht
  | succ f ih =>
    intro ip t ht
    rw [packbitsTags] at ht
    by_cases hip : ip < input.size
    · rw [if_pos hip] at ht
      dsimp only at ht
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128] at ht
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn] at ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hip
          · exact ih _ _ ht
        · rw [if_neg hn] at ht
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop] at ht
            exact ih _ _ ht
          · rw [if_neg hnoop] at ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hip
            · exact ih _ _ ht
      · rw [if_neg h128] at ht
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hip
        · exact ih _ _ ht
    · rw [if_neg hip] at ht
      simp at ht


/-- The public PackBits decoder's packet tags follow the cursor sequence. -/
theorem packbitsDecode_chunks_tags {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      (chunks.map Prod.snd) <+: packbitsTags input (input.size + 1) 0 := by
  unfold packbitsDecode at h
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecodeGo_tags input outCap _ 0 #[] out h
  exact ⟨chunks, by simpa using hc1, hc2, hcp⟩

/-- Every packet tag of the public PackBits decoder is a start below the
input size. -/
theorem packbitsDecode_chunks_tags_lt {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      (∀ p ∈ chunks, p.2 < input.size) := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecode_chunks_tags h
  exact ⟨chunks, hc1, hc2, fun p hp => by
    exact packbitsTags_lt input _ _ _ (List.IsPrefix.mem (List.mem_map.mpr ⟨p, hp, rfl⟩) hcp)⟩


theorem packbitsTags_ge (input : ByteArray) :
    ∀ (fuel ip t : Nat), t ∈ packbitsTags input fuel ip → ip ≤ t := by
  intro fuel
  induction fuel with
  | zero => intro ip t ht; simp [packbitsTags] at ht
  | succ f ih =>
    intro ip t ht
    rw [packbitsTags] at ht
    by_cases hip : ip < input.size
    · rw [if_pos hip] at ht
      dsimp only at ht
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128] at ht
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn] at ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact Nat.le_refl _
          · have := ih _ _ ht; omega
        · rw [if_neg hn] at ht
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop] at ht
            have := ih _ _ ht; omega
          · rw [if_neg hnoop] at ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact Nat.le_refl _
            · have := ih _ _ ht; omega
      · rw [if_neg h128] at ht
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl _
        · have := ih _ _ ht; omega
    · rw [if_neg hip] at ht
      simp at ht

theorem packbitsTags_pairwise (input : ByteArray) :
    ∀ (fuel ip : Nat), (packbitsTags input fuel ip).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero => intro ip; simp [packbitsTags]
  | succ f ih =>
    intro ip
    rw [packbitsTags]
    by_cases hip : ip < input.size
    · rw [if_pos hip]
      dsimp only
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128]
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn]
          rw [List.pairwise_cons]
          refine ⟨fun t ht => ?_, ih _⟩
          have := packbitsTags_ge input f (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1)) t ht
          omega
        · rw [if_neg hn]
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop]
            exact ih _
          · rw [if_neg hnoop]
            rw [List.pairwise_cons]
            exact ⟨fun t ht => by have := packbitsTags_ge input f (ip + 2) t ht; omega, ih _⟩
      · rw [if_neg h128]
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn]
        rw [List.pairwise_cons]
        exact ⟨fun t ht => by
          have := packbitsTags_ge input f (ip + 1 + (((input.get! ip).toNat : Int).toNat + 1)) t ht
          omega, ih _⟩
    · rw [if_neg hip]
      simp


/-- The packet tags of a full decode are strictly increasing. -/
theorem packbitsDecode_chunks_tags_pairwise {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      (chunks.map Prod.snd).Pairwise (· < ·) := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecode_chunks_tags h
  exact ⟨chunks, hc1, hc2,
    List.Pairwise.sublist (List.IsPrefix.sublist hcp) (packbitsTags_pairwise input _ _)⟩


theorem packbitsTags_length_le (input : ByteArray) :
    ∀ (fuel ip : Nat), (packbitsTags input fuel ip).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro ip; simp [packbitsTags]
  | succ f ih =>
    intro ip
    rw [packbitsTags]
    by_cases hip : ip < input.size
    · rw [if_pos hip]
      dsimp only
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128]
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn]
          simp only [List.length_cons]
          have := ih (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1))
          omega
        · rw [if_neg hn]
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop]
            have := ih (ip + 1)
            omega
          · rw [if_neg hnoop]
            simp only [List.length_cons]
            have := ih (ip + 2)
            omega
      · rw [if_neg h128]
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn]
        simp only [List.length_cons]
        have := ih (ip + 1 + ((((input.get! ip).toNat : Int) - 0).toNat + 1))
        omega
    · rw [if_neg hip]
      simp

/-- A full decode emits at most one packet per input byte (plus one). -/
theorem packbitsDecode_chunks_length_le {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      chunks.length ≤ input.size + 1 := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecode_chunks_tags h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := List.IsPrefix.length_le hcp
  rw [List.length_map] at hlen
  have := packbitsTags_length_le input (input.size + 1) 0
  omega


/-- The chunk tags are exactly the first `chunks.length` entries of the
cursor sequence. -/
theorem packbitsDecode_chunks_tags_eq_take {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      chunks.map Prod.snd =
        (packbitsTags input (input.size + 1) 0).take chunks.length := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecode_chunks_tags h
  refine ⟨chunks, hc1, hc2, ?_⟩
  rcases hcp with ⟨t, ht⟩
  rw [← ht, ← List.length_map (f := Prod.snd), List.take_left]


/-- At every index the chunk tag is the corresponding entry of the cursor
sequence. -/
theorem packbitsDecode_chunks_tags_getElem {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      chunks.length ≤ (packbitsTags input (input.size + 1) 0).length ∧
      (∀ (i : Nat) (hi : i < chunks.length)
        (hi' : i < (packbitsTags input (input.size + 1) 0).length),
        (chunks[i]'hi).2 = (packbitsTags input (input.size + 1) 0)[i]'hi') := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := packbitsDecode_chunks_tags_eq_take h
  refine ⟨chunks, hc1, hc2, ?_, ?_⟩
  · have hlen := congrArg List.length htake
    simp only [List.length_map, List.length_take] at hlen
    omega
  · intro i hi hi'
    have hsome : (chunks.map Prod.snd)[i]? = (packbitsTags input (input.size + 1) 0)[i]? := by
      rw [htake, List.getElem?_take, if_pos hi]
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hsome
    simpa using hsome


/-- One-step unfolding of `packbitsTags`, as a plain if tree. -/
theorem packbitsTags_succ (input : ByteArray) (f ip : Nat) :
    packbitsTags input (f + 1) ip =
      (if ip < input.size then
        let b := input.get! ip
        let n : Int := (b.toNat : Int) - (if b.toNat ≥ 128 then 256 else 0)
        if n ≥ 0 then ip :: packbitsTags input f (ip + 1 + (n.toNat + 1))
        else if b.toNat == 128 then packbitsTags input f (ip + 1)
        else ip :: packbitsTags input f (ip + 2)
      else []) := rfl

theorem packbitsTags_prefix_succ (input : ByteArray) :
    ∀ (f ip : Nat), packbitsTags input f ip <+: packbitsTags input (f + 1) ip := by
  intro f
  induction f with
  | zero => intro ip; exact List.nil_prefix
  | succ f ih =>
    intro ip
    rw [packbitsTags_succ input f ip, packbitsTags_succ input (f + 1) ip]
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceIte]
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte]
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte]
          exact List.cons_prefix_cons.mpr
            ⟨rfl, ih (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1))⟩
        · simp only [hn, ↓reduceIte]
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte]
            exact ih (ip + 1)
          · simp only [hnoop, ↓reduceIte]
            exact List.cons_prefix_cons.mpr ⟨rfl, ih (ip + 2)⟩
      · simp only [h128, ↓reduceIte]
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        simp only [hn, ↓reduceIte]
        exact List.cons_prefix_cons.mpr
          ⟨rfl, ih (ip + 1 + ((((input.get! ip).toNat : Int) - 0).toNat + 1))⟩
    · simp only [hip, ↓reduceIte]
      exact List.nil_prefix

theorem packbitsTags_prefix_add (input : ByteArray) :
    ∀ (k f ip : Nat), packbitsTags input f ip <+: packbitsTags input (f + k) ip := by
  intro k
  induction k with
  | zero => intro f ip; simp
  | succ k ih =>
    intro f ip
    exact (ih f ip).trans (packbitsTags_prefix_succ input (f + k) ip)


theorem packbitsTags_packet_ne (input : ByteArray) :
    ∀ (fuel ip t : Nat), t ∈ packbitsTags input fuel ip → packbitsPacket input t ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro ip t ht; simp [packbitsTags] at ht
  | succ f ih =>
    intro ip t ht
    rw [packbitsTags] at ht
    by_cases hip : ip < input.size
    · rw [if_pos hip] at ht
      dsimp only at ht
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128] at ht
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn] at ht
          have hhead : packbitsPacket input ip ≠ [] := by
            rw [packbitsPacket]
            simp only [hip, h128, ↓reduceIte]
            rw [if_pos hn]
            simp
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hhead
          · exact ih _ _ ht
        · rw [if_neg hn] at ht
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop] at ht
            exact ih _ _ ht
          · rw [if_neg hnoop] at ht
            have hhead : packbitsPacket input ip ≠ [] := by
              rw [packbitsPacket]
              simp only [hip, h128, ↓reduceIte]
              rw [if_neg hn, if_neg hnoop]
              have hcnt : (1 - (((input.get! ip).toNat : Int) - 256)).toNat ≠ 0 := by omega
              simpa using hcnt
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hhead
            · exact ih _ _ ht
      · rw [if_neg h128] at ht
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn] at ht
        have hhead : packbitsPacket input ip ≠ [] := by
          rw [packbitsPacket]
          simp only [hip, h128, ↓reduceIte]
          rw [if_pos (by omega : ((input.get! ip).toNat : Int) - 0 ≥ 0)]
          simp
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hhead
        · exact ih _ _ ht
    · rw [if_neg hip] at ht
      simp at ht


/-- No chunk emitted by a full PackBits decode is empty. -/
theorem packbitsDecode_chunks_nonempty {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      (∀ p ∈ chunks, p.1 ≠ []) := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := packbitsDecode_chunks_tags_eq_take h
  refine ⟨chunks, hc1, hc2, fun p hp => ?_⟩
  have hmem : p.2 ∈ (packbitsTags input (input.size + 1) 0).take chunks.length := by
    rw [← htake]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hne := packbitsTags_packet_ne input _ _ _ (List.mem_of_mem_take hmem)
  rw [hc2 p hp]
  exact hne


/-- The tag list is also the take of the cursor sequence at any larger
fuel. -/
theorem packbitsDecode_chunks_tags_eq_take_add {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : packbitsDecode input outCap = some out) (k : Nat) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      chunks.map Prod.snd =
        (packbitsTags input (input.size + 1 + k) 0).take chunks.length := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := packbitsDecode_chunks_tags_eq_take h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen : chunks.length ≤ (packbitsTags input (input.size + 1) 0).length := by
    have := congrArg List.length htake
    simp only [List.length_map, List.length_take] at this
    omega
  rw [htake]
  rcases packbitsTags_prefix_add input k (input.size + 1) 0 with ⟨t, ht⟩
  rw [← ht]
  exact (List.take_append_of_le_length hlen).symm


private theorem list_get!_eq_getElem {α : Type} [Inhabited α] {l : List α} {i : Nat}
    (h : i < l.length) : l[i]! = l[i] := by
  rw [LawfulGetElem.getElem!_def, List.getElem?_eq_getElem h]

theorem packbitsTags_get!_ge (input : ByteArray) :
    ∀ (fuel ip j : Nat), j < (packbitsTags input fuel ip).length →
      ip + 2 * j ≤ (packbitsTags input fuel ip)[j]! := by
  intro fuel
  induction fuel with
  | zero => intro ip j hj; simp [packbitsTags] at hj
  | succ f ih =>
    intro ip j hj
    rw [packbitsTags] at hj ⊢
    by_cases hip : ip < input.size
    · rw [if_pos hip] at hj ⊢
      dsimp only at hj ⊢
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · rw [if_pos h128] at hj ⊢
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · rw [if_pos hn] at hj ⊢
          cases j with
          | zero => simp
          | succ j =>
            rw [List.getElem!_cons_succ]
            simp only [List.length_cons] at hj
            have := ih (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1)) j (by omega)
            omega
        · rw [if_neg hn] at hj ⊢
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · rw [if_pos hnoop] at hj ⊢
            have := ih (ip + 1) j hj
            omega
          · rw [if_neg hnoop] at hj ⊢
            cases j with
            | zero => simp
            | succ j =>
              rw [List.getElem!_cons_succ]
              simp only [List.length_cons] at hj
              have := ih (ip + 2) j (by omega)
              omega
      · rw [if_neg h128] at hj ⊢
        have hn : ((input.get! ip).toNat : Int) - 0 ≥ 0 := by omega
        rw [if_pos hn] at hj ⊢
        cases j with
        | zero => simp
        | succ j =>
          rw [List.getElem!_cons_succ]
          simp only [List.length_cons] at hj
          have := ih (ip + 1 + ((((input.get! ip).toNat : Int) - 0).toNat + 1)) j (by omega)
          omega
    · rw [if_neg hip] at hj
      simp at hj

theorem packbitsTags_get!_lt (input : ByteArray) :
    ∀ (fuel ip j : Nat), j < (packbitsTags input fuel ip).length →
      (packbitsTags input fuel ip)[j]! < input.size := by
  intro fuel ip j hj
  rw [list_get!_eq_getElem hj]
  exact packbitsTags_lt input fuel ip _ (List.getElem_mem hj)

/-- Every cursor entry lies in `[ip + 2j, input.size)`. -/
theorem packbitsTags_get!_interval (input : ByteArray) :
    ∀ (fuel ip j : Nat), j < (packbitsTags input fuel ip).length →
      ip + 2 * j ≤ (packbitsTags input fuel ip)[j]! ∧
        (packbitsTags input fuel ip)[j]! < input.size := by
  intro fuel ip j hj
  exact ⟨packbitsTags_get!_ge input fuel ip j hj, packbitsTags_get!_lt input fuel ip j hj⟩

theorem packbitsTags_length_le_half (input : ByteArray) (fuel ip : Nat) :
    2 * (packbitsTags input fuel ip).length ≤ input.size + 1 := by
  by_cases hlen : (packbitsTags input fuel ip).length = 0
  · omega
  · have hj : (packbitsTags input fuel ip).length - 1 <
        (packbitsTags input fuel ip).length := by omega
    have hge := packbitsTags_get!_ge input fuel ip _ hj
    have hmem : (packbitsTags input fuel ip)[(packbitsTags input fuel ip).length - 1]! ∈
        packbitsTags input fuel ip := by
      rw [list_get!_eq_getElem hj]
      exact List.getElem_mem hj
    have hlt := packbitsTags_lt input fuel ip _ hmem
    omega

theorem packbitsDecode_chunks_length_le_half {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      2 * chunks.length ≤ input.size + 1 := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := packbitsDecode_chunks_tags h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := List.IsPrefix.length_le hcp
  rw [List.length_map] at hlen
  have hb := packbitsTags_length_le_half input (input.size + 1) 0
  omega


/-- Every chunk tag of a full decode lies in `[2i, input.size)`. -/
theorem packbitsDecode_chunk_tags_interval {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < chunks.length),
        2 * i ≤ (chunks[i]'hi).2 ∧ (chunks[i]'hi).2 < input.size := by
  obtain ⟨chunks, hc1, hc2, hlen, hget⟩ := packbitsDecode_chunks_tags_getElem h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  have hi' : i < (packbitsTags input (input.size + 1) 0).length := by omega
  have hinter := packbitsTags_get!_interval input (input.size + 1) 0 i hi'
  rw [list_get!_eq_getElem hi'] at hinter
  rw [hget i hi hi']
  simpa using hinter


/-- Pointwise get! form of the take characterization for the packet tags. -/
theorem packbitsDecode_chunks_tags_map_get! {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < (chunks.map Prod.snd).length),
        (chunks.map Prod.snd)[i]! = (packbitsTags input (input.size + 1) 0)[i]! := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := packbitsDecode_chunks_tags_eq_take h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  have hmin : i < min chunks.length (packbitsTags input (input.size + 1) 0).length := by
    have h0 : i < (List.take chunks.length (packbitsTags input (input.size + 1) 0)).length := by
      rw [← htake]
      exact hi
    rwa [List.length_take] at h0
  have hlen : i < (packbitsTags input (input.size + 1) 0).length :=
    Nat.lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  have htake_i : i < (List.take chunks.length (packbitsTags input (input.size + 1) 0)).length := by
    rw [List.length_take]
    exact hmin
  rw [htake, list_get!_eq_getElem htake_i, list_get!_eq_getElem hlen]
  exact List.getElem_take


/-- The decoded size is the sum of the packet chunk sizes. -/
theorem packbitsDecode_chunks_sum {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      out.size = (chunks.map (fun p => p.1.length)).sum := by
  obtain ⟨chunks, hc1, hc2⟩ := packbitsDecode_chunks h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := congrArg List.length hc1
  simpa [List.length_flatten, List.length_map, Array.length_toList, Function.comp_def] using hlen


private theorem append_prefix_append {α : Type} {a m1 m2 : List α}
    (h : m1 <+: m2) : a ++ m1 <+: a ++ m2 := by
  rcases h with ⟨t, ht⟩
  exact ⟨t, by rw [List.append_assoc, ht]⟩

theorem packbitsRef_prefix_succ (input : ByteArray) :
    ∀ (f ip : Nat), packbitsRef input f ip <+: packbitsRef input (f + 1) ip := by
  intro f
  induction f with
  | zero => intro ip; exact List.nil_prefix
  | succ f ih =>
    intro ip
    rw [packbitsRef]
    rw [packbitsRef]
    by_cases hip : ip < input.size
    · simp only [hip, ↓reduceIte]
      by_cases h128 : (input.get! ip).toNat ≥ 128
      · simp only [h128, ↓reduceIte]
        by_cases hn : ((input.get! ip).toNat : Int) - 256 ≥ 0
        · simp only [hn, ↓reduceIte]
          by_cases hguard : ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1) >
              input.size
          · simp only [hguard, ↓reduceIte]
            exact List.nil_prefix
          · simp only [hguard, ↓reduceIte]
            exact append_prefix_append (ih (ip + 1 + ((((input.get! ip).toNat : Int) - 256).toNat + 1)))
        · simp only [hn, ↓reduceIte]
          by_cases hnoop : ((input.get! ip).toNat == 128) = true
          · simp only [hnoop, ↓reduceIte]
            exact ih (ip + 1)
          · simp only [hnoop, ↓reduceIte]
            by_cases hguard : ip + 1 ≥ input.size
            · simp only [hguard, ↓reduceIte]
              exact List.nil_prefix
            · simp only [hguard, ↓reduceIte]
              exact append_prefix_append (ih (ip + 2))
      · simp only [h128, ↓reduceIte]
        by_cases hn : ((input.get! ip).toNat : Int) - 0 ≥ 0
        · simp only [hn, ↓reduceIte]
          by_cases hguard : ip + 1 + ((((input.get! ip).toNat : Int) - 0).toNat + 1) >
              input.size
          · simp only [hguard, ↓reduceIte]
            exact List.nil_prefix
          · simp only [hguard, ↓reduceIte]
            exact append_prefix_append (ih (ip + 1 + ((((input.get! ip).toNat : Int) - 0).toNat + 1)))
        · exact absurd (Int.natCast_nonneg _) hn
    · simp only [hip, ↓reduceIte]
      exact List.nil_prefix

theorem packbitsRef_prefix_add (input : ByteArray) :
    ∀ (k f ip : Nat), packbitsRef input f ip <+: packbitsRef input (f + k) ip := by
  intro k
  induction k with
  | zero => intro f ip; simp
  | succ k ih =>
    intro f ip
    exact (ih f ip).trans (packbitsRef_prefix_succ input (f + k) ip)


private theorem drop_get!_cons (input : ByteArray) {ip : Nat} (h : ip < input.size) :
    input.data.toList.drop ip =
      input.get! ip :: input.data.toList.drop (ip + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  congr 1
  show input.data.toList[ip] = input.data[ip]!
  rw [← Array.getElem!_toList, list_get!_eq_getElem (by simpa using h)]

theorem packbitsRef_prefix_spec (input : ByteArray) :
    ∀ (fuel ip : Nat), ip ≤ input.size → input.size ≤ fuel + ip →
      packbitsRef input fuel ip <+: packbitsSpec (input.data.toList.drop ip) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ip hip hfuel
    have hsz : ip = input.size := by omega
    subst hsz
    rw [packbitsRef]
    have hd : input.data.toList.drop input.size = [] := by
      rw [List.drop_eq_nil_iff]
      simp
    rw [hd]
    simp [packbitsSpec]
  | succ f ih =>
    intro ip hip hfuel
    have hs : input.size = input.data.size := rfl
    rw [packbitsRef]
    by_cases hlt : ip < input.size
    · simp only [hlt, ↓reduceDIte]
      rw [drop_get!_cons input hlt, packbitsSpec.eq_def]
      dsimp only
      by_cases hn : ((input.get! ip).toNat : Int) -
          (if (input.get! ip).toNat ≥ 128 then 256 else 0) ≥ 0
      · simp only [hn, ↓reduceIte]
        by_cases hguard : ip + 1 + ((((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0)).toNat + 1) > input.size
        · simp only [hguard, ↓reduceIte]
          exact List.nil_prefix
        · simp only [hguard, ↓reduceIte]
          rw [literal_chunk_eq input ip _ (by
            rw [Array.length_toList]
            omega)]
          rw [List.drop_drop]
          exact append_prefix_append (ih (ip + 1 + ((((input.get! ip).toNat : Int) -
            (if (input.get! ip).toNat ≥ 128 then 256 else 0)).toNat + 1))
            (by omega) (by omega))
      · simp only [hn, ↓reduceIte]
        by_cases hnoop : ((input.get! ip).toNat == 128) = true
        · rw [if_pos hnoop, if_pos hnoop]
          exact ih (ip + 1) (by omega) (by omega)
        · rw [if_neg hnoop, if_neg hnoop]
          by_cases hguard : ip + 1 ≥ input.size
          · simp only [hguard, ↓reduceIte]
            exact List.nil_prefix
          · simp only [hguard, ↓reduceIte]
            have h2 : ip + 1 < input.size := by omega
            rw [drop_get!_cons input h2]
            dsimp only
            exact append_prefix_append (ih (ip + 2) (by omega) (by omega))
    · simp only [hlt, ↓reduceIte]
      have hsz : ip = input.size := by omega
      subst hsz
      have hd : input.data.toList.drop input.size = [] := by
        rw [List.drop_eq_nil_iff]
        simp
      rw [hd]
      simp [packbitsSpec]

/-- The public decoder's output is a prefix of the declarative expansion. -/
theorem packbitsDecode_prefix_spec {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : packbitsDecode input outCap = some out) :
    out.toList <+: packbitsSpec input.data.toList := by
  obtain ⟨l, hl, hpre⟩ := packbitsDecode_spec h
  rw [hl]
  exact hpre.trans (packbitsRef_prefix_spec input (input.size + 1) 0
    (Nat.zero_le _) (by omega))


/-- get! form of the chunk-level tag interval. -/
theorem packbitsDecode_chunk_tags_get!_interval {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : packbitsDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, PacketOk input p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < chunks.length),
        2 * i ≤ (chunks[i]!).2 ∧ (chunks[i]!).2 < input.size := by
  obtain ⟨chunks, hc1, hc2, hstep⟩ := packbitsDecode_chunk_tags_interval h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  rw [list_get!_eq_getElem hi]
  exact hstep i hi

end Dng

