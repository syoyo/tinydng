import Dng.Proofs.TiffEntry
import Dng.Encode.TiffGrid
import Dng.Proofs.LjpegHeaderM

/-!
# Grid writer IFD entries parse back

`ifdEntryA tag typ cnt vb ext` (SHORT/LONG, any count, inline when the value
bytes fit, else a pointer) is read by `parseEntryRow` as an entry whose data
offset is the inline slot or `ext`; elements read back through `uintAt`.
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- Bytes `i .. i+3` hold `le32L v`. -/
def At32 (b : ByteArray) (i v : Nat) : Prop := ∀ k, k < 4 → b.get! (i + k) = (le32L v).getD k 0
def At16 (b : ByteArray) (i v : Nat) : Prop := ∀ k, k < 2 → b.get! (i + k) = (le16L v).getD k 0

theorem dec32_of (b : ByteArray) (i v : Nat) (hv : v < 4294967296) (h : At32 b i v) :
    (decU32 false b i).toNat = v := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  rw [decU32_le, show i + 1 = i + 1 from rfl]
  rw [show i = i + 0 from rfl, h0, show i + 0 + 1 = i + 1 by omega, h1,
    show i + 0 + 2 = i + 2 by omega, h2, show i + 0 + 3 = i + 3 by omega, h3]
  simp only [le32L, le16L, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ, toNat_ofNat8]
  omega

theorem dec16_of (b : ByteArray) (i v : Nat) (hv : v < 65536) (h : At16 b i v) :
    (decU16 false b i).toNat = v := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  rw [decU16_le, show i = i + 0 from rfl, h0, show i + 0 + 1 = i + 1 by omega, h1]
  simp only [le16L, List.getD_cons_zero, List.getD_cons_succ, toNat_ofNat8]
  omega

/-- Element size of the SHORT (3) / LONG (4) types the writer uses. -/
def tsz (typ : Nat) : Nat := if typ = 3 then 2 else 4

theorem tiffTypeSize_tsz (typ : Nat) (htyp : typ = 3 ∨ typ = 4) :
    tiffTypeSize (UInt16.ofNat typ) = tsz typ := by
  rcases htyp with rfl | rfl <;> decide

/-- The entry an `ifdEntryA` row parses to. -/
def aEntry (pos tag typ cnt : Nat) (vb : List UInt8) (ext : Nat) : Entry :=
  { tag := UInt16.ofNat tag, typ := UInt16.ofNat typ, count := (UInt32.ofNat cnt).toUInt64,
    typeSize := tsz typ, dataOff := if vb.length ≤ 4 then pos + 8 else ext, inlineCap := 4 }

theorem ifdEntryA_length (tag typ cnt : Nat) (vb : List UInt8) (ext : Nat) :
    (ifdEntryA tag typ cnt vb ext).length = 12 := by
  unfold ifdEntryA
  split
  · simp [le16L, le32L]; omega
  · simp [le16L, le32L]

theorem parseEntryRow_A (doc : Document) (pos tag typ cnt : Nat) (vb : List UInt8) (ext : Nat)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (htyp : typ = 3 ∨ typ = 4) (htag : tag < 65536) (hcnt : cnt < 4294967296)
    (hvb : vb.length = cnt * tsz typ) (hext : ext < 4294967296)
    (hsz : pos + 12 ≤ doc.data.size)
    (hb : ∀ k, k < 12 → doc.data.get! (pos + k) = (ifdEntryA tag typ cnt vb ext).getD k 0) :
    parseEntryRow doc pos 12 4 { data := doc.data, pos, endian := .little } =
      .ok (aEntry pos tag typ cnt vb ext) := by
  let row := doc.data.extract pos (pos + 12)
  have R : ∀ k, k < 12 → row.get! k = (ifdEntryA tag typ cnt vb ext).getD k 0 := by
    intro k hk; rw [extract_get! _ _ _ _ (by omega) hsz, hb k hk]
  have hpre : ∀ k, k < 8 → (ifdEntryA tag typ cnt vb ext).getD k 0 =
      (le16L tag ++ le16L typ ++ le32L cnt).getD k 0 := by
    intro k hk
    unfold ifdEntryA
    rw [getD_app_l _ _ _ (by simp [le16L, le32L]; omega)]
  have E : ∀ k, k < 8 → row.get! k = (le16L tag ++ le16L typ ++ le32L cnt).getD k 0 :=
    fun k hk => by rw [R k (by omega), hpre k hk]
  have htagE : decU16 false row 0 = UInt16.ofNat tag := by
    apply UInt16.toNat_inj.mp
    rw [dec16_of row 0 tag htag (fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rw [E _ (by omega)] <;> rfl),
      UInt16.toNat_ofNat']
    omega
  have htypE : decU16 false row 2 = UInt16.ofNat typ := by
    apply UInt16.toNat_inj.mp
    rw [dec16_of row 2 typ (by omega) (fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rw [E _ (by omega)] <;> rfl),
      UInt16.toNat_ofNat']
    omega
  have hcntE : (decU32 false row 4).toNat = cnt := by
    apply dec32_of row 4 cnt hcnt
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rw [E _ (by omega)] <;> rfl
  have hts := tiffTypeSize_tsz typ htyp
  have hts0 : tsz typ ≠ 0 := by unfold tsz; split <;> decide
  unfold parseEntryRow
  simp only [Reader.readBytes]
  simp [hsz, hbig, htiff, show doc.data.extract pos (pos + 12) = row from rfl, htagE, htypE, hts,
    hts0]
  have hcnt64 : (decU32 false row 4).toUInt64 = (UInt32.ofNat cnt).toUInt64 := by
    congr 1; apply UInt32.toNat_inj.mp; rw [hcntE, UInt32.toNat_ofNat']; omega
  rw [hcntE, hcnt64]
  have hov : ¬ (18446744073709551615 / tsz typ < cnt) := by unfold tsz; split <;> omega
  simp only [hov, if_false, ← hvb]
  by_cases hfit : vb.length ≤ 4
  · simp [hfit, aEntry]
    rfl
  · simp only [hfit, if_false]
    have hextE : (decU32 false row 8).toNat = ext := by
      apply dec32_of row 8 ext hext
      intro k hk
      rw [R _ (by omega)]
      unfold ifdEntryA
      rw [if_neg hfit, getD_app_r _ _ _ (by simp [le16L, le32L])]
      simp only [le16L, le32L, List.length_append, List.length_cons, List.length_nil]
      congr 1
      omega
    simp [hextE, aEntry, hfit]
    rfl

/-- Encoded value bytes of a SHORT/LONG array. -/
def encVals (typ : Nat) (vals : List Nat) : List UInt8 := if typ = 3 then le16s vals else le32s vals

theorem flatMap_len_const {α : Type} (K : Nat) (f : α → List UInt8) (hf : ∀ a, (f a).length = K) :
    ∀ l : List α, (l.flatMap f).length = l.length * K := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.succ_mul]; omega

theorem le16L_length (v : Nat) : (le16L v).length = 2 := rfl
theorem le32L_length (v : Nat) : (le32L v).length = 4 := rfl

theorem encVals_length (typ : Nat) (vals : List Nat) :
    (encVals typ vals).length = vals.length * tsz typ := by
  unfold encVals tsz le16s le32s
  split
  · exact flatMap_len_const 2 _ le16L_length vals
  · exact flatMap_len_const 4 _ le32L_length vals

theorem aEntry_uintAt (doc : Document) (pos tag typ cnt ext : Nat) (vals : List Nat)
    (hbig : doc.bigEndian = false) (htyp : typ = 3 ∨ typ = 4)
    (hv : ∀ v ∈ vals, v < (if typ = 3 then 65536 else 4294967296))
    (hD : ∀ k, k < (encVals typ vals).length →
      doc.data.get! ((aEntry pos tag typ cnt (encVals typ vals) ext).dataOff + k) =
        (encVals typ vals).getD k 0)
    (hsz : (aEntry pos tag typ cnt (encVals typ vals) ext).dataOff + (encVals typ vals).length ≤
      doc.data.size)
    (i : Nat) (hi : i < vals.length) :
    (aEntry pos tag typ cnt (encVals typ vals) ext).uintAt doc i = some (UInt64.ofNat vals[i]) := by
  have hlen := encVals_length typ vals
  generalize hDo : (aEntry pos tag typ cnt (encVals typ vals) ext).dataOff = D at hD hsz
  have hvi := hv vals[i] (List.getElem_mem hi)
  have hle : (i + 1) * tsz typ ≤ vals.length * tsz typ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hle
  unfold Entry.uintAt
  simp only [hDo]
  rcases htyp with rfl | rfl
  · have hts : tsz 3 = 2 := rfl
    rw [hts] at hlen hle
    have hA : At16 doc.data (D + i * 2) vals[i] := by
      intro k hk
      rw [show D + i * 2 + k = D + (2 * i + k) by omega, hD _ (by omega)]
      unfold encVals le16s
      simp only [if_true]
      exact getD_flatMapK 2 le16L le16L_length vals i k hi hk
    have hdec := dec16_of doc.data (D + i * 2) vals[i] (by simpa using hvi) hA
    simp [aEntry, hts, hbig, show ¬ (D + i * 2 + 2 > doc.data.size) by omega]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    simp only [UInt16.toNat_toUInt64, UInt32.toNat_toUInt64, hdec]
    simp at hvi; omega
  · have hts : tsz 4 = 4 := rfl
    rw [hts] at hlen hle
    have hA : At32 doc.data (D + i * 4) vals[i] := by
      intro k hk
      rw [show D + i * 4 + k = D + (4 * i + k) by omega, hD _ (by omega)]
      unfold encVals le32s
      simp only [show ¬ ((4 : Nat) = 3) by decide, if_false]
      exact getD_flatMapK 4 le32L le32L_length vals i k hi hk
    have hdec := dec32_of doc.data (D + i * 4) vals[i] (by simpa using hvi) hA
    simp [aEntry, hts, hbig, show ¬ (D + i * 4 + 4 > doc.data.size) by omega]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat']
    simp only [UInt16.toNat_toUInt64, UInt32.toNat_toUInt64, hdec]
    simp at hvi; omega

theorem collectOpt_some {α : Type} (f : Nat → Option α) (g : Nat → α) :
    ∀ n, (∀ i, i < n → f i = some (g i)) → collectOpt n f = some ((List.range n).toArray.map g) := by
  intro n
  induction n with
  | zero => intro _; simp [collectOpt]
  | succ n ih =>
    intro hf
    have := ih (fun i hi => hf i (by omega))
    unfold collectOpt at this ⊢
    rw [List.range_succ, List.foldl_append, this]
    simp [hf n (by omega), List.range_succ]
    apply Array.toList_inj.mp
    simp

theorem aEntry_readU64Array (doc : Document) (idx : UInt32) (pos tag typ ext : Nat) (vals : List Nat)
    (hbig : doc.bigEndian = false) (htyp : typ = 3 ∨ typ = 4)
    (hn : vals.length < 1 <<< 24)
    (hv : ∀ v ∈ vals, v < (if typ = 3 then 65536 else 4294967296))
    (hD : ∀ k, k < (encVals typ vals).length →
      doc.data.get! ((aEntry pos tag typ vals.length (encVals typ vals) ext).dataOff + k) =
        (encVals typ vals).getD k 0)
    (hsz : (aEntry pos tag typ vals.length (encVals typ vals) ext).dataOff +
      (encVals typ vals).length ≤ doc.data.size) :
    readU64Array (aEntry pos tag typ vals.length (encVals typ vals) ext) doc (1 <<< 24) idx =
      .ok (vals.toArray.map UInt64.ofNat) := by
  have hlen := encVals_length typ vals
  have hcnt : (aEntry pos tag typ vals.length (encVals typ vals) ext).count.toNat = vals.length := by
    simp [aEntry, UInt32.toNat_ofNat']; omega
  have hu := aEntry_uintAt doc pos tag typ vals.length ext vals hbig htyp hv hD hsz
  have hcol := collectOpt_some ((aEntry pos tag typ vals.length (encVals typ vals) ext).uintAt doc)
    (fun i => UInt64.ofNat vals[i]!) vals.length (fun i hi => by
    rw [hu i hi, getElem!_pos vals i hi])
  have hts : (aEntry pos tag typ vals.length (encVals typ vals) ext).typeSize = tsz typ := rfl
  have hts0 : tsz typ ≠ 0 := by unfold tsz; split <;> decide
  have hmap : (List.range vals.length).toArray.map (fun i => UInt64.ofNat vals[i]!) =
      vals.toArray.map UInt64.ofNat := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp at h2
      simp [List.getElem?_eq_getElem h2]
  unfold readU64Array
  simp only [hcnt, hts]
  by_cases h0 : vals.length = 0
  · have : vals = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simp at hn ⊢; rfl
  · simp only [show ¬ vals.length > 1 <<< 24 by omega, if_false, h0, beq_iff_eq]
    simp [Entry.payload, hts, hts0, show (aEntry pos tag typ vals.length (encVals typ vals) ext).count.toNat * tsz typ = vals.length * tsz typ by rw [hcnt], ← hlen, hsz, Entry.uints, hcnt, hcol, hmap]
    have hne : vals ≠ [] := fun h => h0 (by simp [h])
    rw [show min vals.length 16777216 = vals.length by omega]
    simp [hne, hcol]
    show Except.ok _ = Except.ok _
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      simp at h1
      simp [List.getElem?_eq_getElem h1]

end Dng
