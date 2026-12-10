import Dng.Proofs.TiffGridIfd

/-!
# Byte layout of the grid writer's output
-/

set_option linter.unusedSimpArgs false

namespace Dng
namespace GridCfg

variable (g : GridCfg) (samples : Array Nat)

theorem extBytes_length (vb : List UInt8) :
    (extBytes vb).length = if vb.length ≤ 4 then 0 else vb.length := by
  unfold extBytes; split <;> simp

theorem le32s_length (l : List Nat) : (le32s l).length = l.length * 4 :=
  flatMap_len_const 4 _ le32L_length l

theorem le16s_length (l : List Nat) : (le16s l).length = l.length * 2 :=
  flatMap_len_const 2 _ le16L_length l

theorem payloads_length : (g.payloads samples).length = g.rects.length := by
  simp [payloads]

theorem lens_length : (g.lens samples).length = g.rects.length := by
  simp [lens, payloads_length]

theorem prefixOffs_length (b : Nat) : ∀ l : List Nat, (prefixOffs b l).length = l.length := by
  intro l
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [prefixOffs, ih]

theorem offs_length : (g.offs samples).length = g.rects.length := by
  simp [offs, prefixOffs_length, lens_length]

theorem offB_ext_length : (extBytes (g.offB samples)).length = g.arrLen := by
  simp [offB, arrLen, extBytes_length, le32s_length, offs_length]

theorem cntB_ext_length : (extBytes (g.cntB samples)).length = g.arrLen := by
  simp [cntB, arrLen, extBytes_length, le32s_length, lens_length]

theorem ents_length : (g.ents samples).length = g.nE := by
  unfold ents nE; split <;> simp

theorem rowsB_length : (g.rowsB samples).length = 12 * g.nE := by
  unfold rowsB
  rw [flatMap_len_const 12 _ (fun e => ifdEntryA_length _ _ _ _ _), ents_length]
  omega

theorem pre_length : (g.pre samples).length = g.payStart := by
  simp only [pre, List.length_append, rowsB_length, offB_ext_length, cntB_ext_length]
  simp [payStart, cntStart, offStart, extStart, le32L, le16L]

theorem write_size :
    (g.write samples).size = g.payStart + ((g.payloads samples).flatten).length := by
  show (g.pre samples ++ (g.payloads samples).flatten).toArray.size = _
  simp [pre_length]

theorem write_get_pre (k : Nat) (hk : k < g.payStart) :
    (g.write samples).get! k = (g.pre samples).getD k 0 := by
  have hl := pre_length g samples
  show (g.pre samples ++ (g.payloads samples).flatten).toArray[k]! = _
  rw [getElem!_pos _ k (by simp; omega)]
  simp only [List.getElem_toArray]
  rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- Entry row `j` of the IFD. -/
def row (j : Nat) : List UInt8 :=
  let e := (g.ents samples)[j]!
  ifdEntryA e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

theorem write_row (j k : Nat) (hj : j < g.nE) (hk : k < 12) :
    (g.write samples).get! (10 + j * 12 + k) = (g.row samples j).getD k 0 := by
  have hl := rowsB_length g samples
  have hps : 10 + 12 * g.nE + 4 ≤ g.payStart := by
    simp only [payStart, cntStart, offStart, extStart]; omega
  rw [write_get_pre g samples _ (by
    have : j * 12 + k < 12 * g.nE := by omega
    omega)]
  unfold pre
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (by simp; omega), show 10 + j * 12 + k - [(0x49 : UInt8), 0x49, 42, 0].length =
    6 + j * 12 + k by simp; omega]
  rw [getD_app_r _ _ _ (by simp [le32L, le16L]; omega),
    show 6 + j * 12 + k - (le32L 8).length = 2 + j * 12 + k by simp [le32L, le16L]; omega]
  rw [getD_app_r _ _ _ (by simp [le16L]; omega), show 2 + j * 12 + k - (le16L g.nE).length = 12 * j + k by
    simp [le16L]; omega]
  rw [getD_app_l _ _ _ (by rw [hl]; omega)]
  unfold rowsB row
  rw [getD_flatMapK 12 _ (fun e => ifdEntryA_length _ _ _ _ _) _ j k
    (by rw [ents_length]; exact hj) hk]
  rw [getElem!_pos _ j (by rw [ents_length]; exact hj)]

theorem getD_skip (A B : List UInt8) (k : Nat) : (A ++ B).getD (A.length + k) 0 = B.getD k 0 := by
  rw [getD_app_r _ _ _ (by omega)]; congr 1; omega

theorem pre_eq : g.pre samples =
    [(0x49 : UInt8), 0x49, 42, 0] ++ (le32L 8 ++ (le16L g.nE ++ (g.rowsB samples ++ (le32L 0 ++
      (extBytes g.bpsB ++ (extBytes (g.offB samples) ++ extBytes (g.cntB samples))))))) := by
  simp [pre, List.append_assoc]

theorem write_count (k : Nat) (hk : k < 2) :
    (g.write samples).get! (8 + k) = (le16L g.nE).getD k 0 := by
  have hps : 10 + 12 * g.nE + 4 ≤ g.payStart := by
    simp only [payStart, cntStart, offStart, extStart]; omega
  rw [write_get_pre g samples _ (by omega), pre_eq]
  rw [show 8 + k = [(0x49 : UInt8), 0x49, 42, 0].length + ((le32L 8).length + k) by
    simp [le32L, le16L]; omega, getD_skip, getD_skip, getD_app_l _ _ _ (by simp [le16L]; omega)]

theorem write_next (k : Nat) (hk : k < 4) :
    (g.write samples).get! (10 + 12 * g.nE + k) = 0 := by
  have hps : 10 + 12 * g.nE + 4 ≤ g.payStart := by
    simp only [payStart, cntStart, offStart, extStart]; omega
  rw [write_get_pre g samples _ (by omega), pre_eq]
  rw [show 10 + 12 * g.nE + k = [(0x49 : UInt8), 0x49, 42, 0].length + ((le32L 8).length +
    ((le16L g.nE).length + ((g.rowsB samples).length + k))) by
    simp [le32L, le16L, rowsB_length]; omega, getD_skip, getD_skip, getD_skip, getD_skip,
    getD_app_l _ _ _ (by simp [le32L, le16L]; omega)]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem write_bpsExt (k : Nat) (hk : k < (extBytes g.bpsB).length) :
    (g.write samples).get! (g.extStart + k) = (extBytes g.bpsB).getD k 0 := by
  have hps : g.extStart + (extBytes g.bpsB).length ≤ g.payStart := by
    simp only [payStart, cntStart, offStart]; omega
  rw [write_get_pre g samples _ (by omega), pre_eq]
  rw [show g.extStart + k = [(0x49 : UInt8), 0x49, 42, 0].length + ((le32L 8).length +
    ((le16L g.nE).length + ((g.rowsB samples).length + ((le32L 0).length + k)))) by
    simp [le32L, le16L, rowsB_length, extStart]; omega, getD_skip, getD_skip, getD_skip, getD_skip,
    getD_skip, getD_app_l _ _ _ hk]

theorem write_offExt (k : Nat) (hk : k < (extBytes (g.offB samples)).length) :
    (g.write samples).get! (g.offStart + k) = (extBytes (g.offB samples)).getD k 0 := by
  have hl := offB_ext_length g samples
  have hps : g.offStart + g.arrLen ≤ g.payStart := by simp only [payStart, cntStart]; omega
  rw [write_get_pre g samples _ (by omega), pre_eq]
  rw [show g.offStart + k = [(0x49 : UInt8), 0x49, 42, 0].length + ((le32L 8).length +
    ((le16L g.nE).length + ((g.rowsB samples).length + ((le32L 0).length +
      ((extBytes g.bpsB).length + k))))) by
    simp [le32L, le16L, rowsB_length, extStart, offStart]; omega, getD_skip, getD_skip, getD_skip,
    getD_skip, getD_skip, getD_skip, getD_app_l _ _ _ hk]

theorem write_cntExt (k : Nat) (hk : k < (extBytes (g.cntB samples)).length) :
    (g.write samples).get! (g.cntStart + k) = (extBytes (g.cntB samples)).getD k 0 := by
  have hl := cntB_ext_length g samples
  have hl2 := offB_ext_length g samples
  have hps : g.cntStart + g.arrLen ≤ g.payStart := by simp only [payStart]; omega
  rw [write_get_pre g samples _ (by omega), pre_eq]
  rw [show g.cntStart + k = [(0x49 : UInt8), 0x49, 42, 0].length + ((le32L 8).length +
    ((le16L g.nE).length + ((g.rowsB samples).length + ((le32L 0).length +
      ((extBytes g.bpsB).length + ((extBytes (g.offB samples)).length + k)))))) by
    simp [le32L, le16L, rowsB_length, extStart, offStart, cntStart, hl2]; omega, getD_skip, getD_skip,
    getD_skip, getD_skip, getD_skip, getD_skip, getD_skip]

theorem prefixOffs_get (b : Nat) : ∀ (l : List Nat) (i : Nat), i < l.length →
    (prefixOffs b l)[i]! = b + (l.take i).sum := by
  intro l
  induction l generalizing b with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp [prefixOffs]
    | succ i =>
      simp only [prefixOffs, List.take_succ_cons, List.sum_cons]
      rw [getElem!_pos _ _ (by simp [prefixOffs_length]; simpa using hi)]
      simp only [List.getElem_cons_succ]
      have := ih (b + a) i (by simpa using hi)
      rw [getElem!_pos _ _ (by simp [prefixOffs_length]; simpa using hi)] at this
      rw [this]; omega

theorem take_flatten_length (P : List (List UInt8)) (i : Nat) :
    ((P.map List.length).take i).sum = (P.take i).flatten.length := by
  rw [← List.map_take, List.length_flatten]

theorem flatten_split (P : List (List UInt8)) (i : Nat) (hi : i < P.length) :
    P.flatten = (P.take i).flatten ++ P[i] ++ (P.drop (i + 1)).flatten := by
  have e : P = P.take i ++ P[i] :: P.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  calc P.flatten = (P.take i ++ P[i] :: P.drop (i + 1)).flatten := congrArg List.flatten e
    _ = _ := by simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

theorem write_payload (i : Nat) (hi : i < g.rects.length) :
    (g.write samples).extract ((g.offs samples)[i]!) ((g.offs samples)[i]! + (g.lens samples)[i]!) =
      ⟨((g.payloads samples)[i]!).toArray⟩ := by
  have hpl := payloads_length g samples
  have hoff : (g.offs samples)[i]! = g.payStart + ((g.payloads samples).take i).flatten.length := by
    unfold offs
    rw [prefixOffs_get _ _ _ (by rw [lens_length]; exact hi)]
    unfold lens; rw [take_flatten_length]
  have hlen : (g.lens samples)[i]! = ((g.payloads samples)[i]!).length := by
    unfold lens
    rw [getElem!_pos _ _ (by simp [hpl]; exact hi), getElem!_pos _ _ (by rw [hpl]; exact hi)]
    simp
  rw [hoff, hlen]
  apply ByteArray.ext
  have hE : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hE]
  have hsplit := flatten_split (g.payloads samples) i (by rw [hpl]; exact hi)
  rw [getElem!_pos _ _ (by rw [hpl]; exact hi)]
  have hx := extract_mid (g.pre samples ++ ((g.payloads samples).take i).flatten).toArray
    ((g.payloads samples)[i]'(by rw [hpl]; exact hi)).toArray
    ((g.payloads samples).drop (i + 1)).flatten.toArray
  have hP : (g.pre samples ++ ((g.payloads samples).take i).flatten).toArray.size =
      g.payStart + ((g.payloads samples).take i).flatten.length := by
    simp [pre_length]
  rw [hP] at hx
  have hD : (g.write samples).data = (g.pre samples ++ (g.payloads samples).flatten).toArray := rfl
  rw [hD, hsplit]
  simp only [Nat.add_sub_cancel_left, Nat.zero_add, Array.extract_empty, Array.empty_append,
    Array.append_empty]
  simpa [List.append_assoc] using hx

end GridCfg
end Dng
