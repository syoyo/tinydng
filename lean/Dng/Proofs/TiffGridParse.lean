import Dng.Proofs.TiffGridLayout

/-!
# Grid writer: IFD rows parse to entries carrying the written values
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem aEntry_data (doc : Document) (pos tag typ cnt : Nat) (vb : List UInt8) (ext : Nat)
    (hrow : ∀ k, k < 12 → doc.data.get! (pos + k) = (ifdEntryA tag typ cnt vb ext).getD k 0)
    (hext : ¬ vb.length ≤ 4 → ∀ k, k < vb.length → doc.data.get! (ext + k) = vb.getD k 0) :
    ∀ k, k < vb.length →
      doc.data.get! ((aEntry pos tag typ cnt vb ext).dataOff + k) = vb.getD k 0 := by
  intro k hk
  by_cases hfit : vb.length ≤ 4
  · simp only [aEntry, hfit, if_true]
    rw [show pos + 8 + k = pos + (8 + k) by omega, hrow _ (by omega)]
    unfold ifdEntryA
    rw [if_pos hfit, show 8 + k = (le16L tag ++ le16L typ ++ le32L cnt).length + k by
      simp [le16L, le32L]]
    rw [GridCfg.getD_skip, getD_app_l _ _ _ hk]
  · simp only [aEntry, hfit, if_false]
    exact hext hfit k hk

theorem le32s_encVals (l : List Nat) : le32s l = encVals 4 l := by simp [encVals]
theorem le16s_encVals (l : List Nat) : le16s l = encVals 3 l := by simp [encVals]

/-- Everything the parser learns from one of the writer's rows. -/
theorem gridRow (doc : Document) (pos tag typ ext : Nat) (vals : List Nat)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (htyp : typ = 3 ∨ typ = 4) (htag : tag < 65536) (hcnt : vals.length < 4294967296)
    (hext32 : ext < 4294967296) (hsz : pos + 12 ≤ doc.data.size)
    (hv : ∀ v ∈ vals, v < (if typ = 3 then 65536 else 4294967296))
    (hrow : ∀ k, k < 12 → doc.data.get! (pos + k) =
      (ifdEntryA tag typ vals.length (encVals typ vals) ext).getD k 0)
    (hext : ¬ (encVals typ vals).length ≤ 4 → ∀ k, k < (encVals typ vals).length →
      doc.data.get! (ext + k) = (encVals typ vals).getD k 0)
    (hextsz : ¬ (encVals typ vals).length ≤ 4 → ext + (encVals typ vals).length ≤ doc.data.size) :
    parseEntryRow doc pos 12 4 { data := doc.data, pos, endian := .little } =
        .ok (aEntry pos tag typ vals.length (encVals typ vals) ext) ∧
      (aEntry pos tag typ vals.length (encVals typ vals) ext).typeSize ≠ 0 ∧
      (∀ i, (hi : i < vals.length) →
        (aEntry pos tag typ vals.length (encVals typ vals) ext).uintAt doc i =
          some (UInt64.ofNat vals[i])) ∧
      (vals.length < 1 <<< 24 → ∀ idx,
        readU64Array (aEntry pos tag typ vals.length (encVals typ vals) ext) doc (1 <<< 24) idx =
          .ok (vals.toArray.map UInt64.ofNat)) := by
  have hlen := encVals_length typ vals
  have hD := aEntry_data doc pos tag typ vals.length (encVals typ vals) ext hrow hext
  have hDsz : (aEntry pos tag typ vals.length (encVals typ vals) ext).dataOff +
      (encVals typ vals).length ≤ doc.data.size := by
    by_cases hfit : (encVals typ vals).length ≤ 4
    · simp only [aEntry, hfit, if_true]; omega
    · simp only [aEntry, hfit, if_false]; exact hextsz hfit
  refine ⟨parseEntryRow_A doc pos tag typ vals.length (encVals typ vals) ext hbig htiff htyp htag
      hcnt hlen hext32 hsz hrow, ?_, aEntry_uintAt doc pos tag typ vals.length ext vals hbig htyp hv
      hD hDsz, fun hn idx => aEntry_readU64Array doc idx pos tag typ ext vals hbig htyp hn hv hD hDsz⟩
  show tsz typ ≠ 0
  unfold tsz; split <;> decide

theorem encVals_single_fit (typ x : Nat) (htyp : typ = 3 ∨ typ = 4) :
    (encVals typ [x]).length ≤ 4 := by
  rw [encVals_length]; unfold tsz; split <;> simp

namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

theorem payStart_ge : 10 + 12 * g.nE + 4 ≤ g.payStart := by
  simp only [payStart, cntStart, offStart, extStart]; omega

theorem gridRowAt (doc : Document) (hdata : doc.data = g.write samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (j : Nat) (hj : j < g.nE) (tag typ ext : Nat) (vals : List Nat)
    (hr : g.row samples j = ifdEntryA tag typ vals.length (encVals typ vals) ext)
    (htyp : typ = 3 ∨ typ = 4) (htag : tag < 65536) (hcnt : vals.length < 4294967296)
    (hext32 : ext < 4294967296)
    (hv : ∀ v ∈ vals, v < (if typ = 3 then 65536 else 4294967296))
    (hext : ¬ (encVals typ vals).length ≤ 4 → ∀ k, k < (encVals typ vals).length →
      doc.data.get! (ext + k) = (encVals typ vals).getD k 0)
    (hextsz : ¬ (encVals typ vals).length ≤ 4 → ext + (encVals typ vals).length ≤ doc.data.size) :
    parseEntryRow doc (10 + j * 12) 12 4 { data := doc.data, pos := 10 + j * 12, endian := .little } =
        .ok (aEntry (10 + j * 12) tag typ vals.length (encVals typ vals) ext) ∧
      (aEntry (10 + j * 12) tag typ vals.length (encVals typ vals) ext).typeSize ≠ 0 ∧
      (∀ i, (hi : i < vals.length) →
        (aEntry (10 + j * 12) tag typ vals.length (encVals typ vals) ext).uintAt doc i =
          some (UInt64.ofNat vals[i])) ∧
      (vals.length < 1 <<< 24 → ∀ idx,
        readU64Array (aEntry (10 + j * 12) tag typ vals.length (encVals typ vals) ext) doc
          (1 <<< 24) idx = .ok (vals.toArray.map UInt64.ofNat)) := by
  have hsz := write_size g samples
  have hps := payStart_ge g
  rw [← hdata] at hsz
  exact gridRow doc (10 + j * 12) tag typ ext vals hbig htiff htyp htag hcnt hext32
    (by rw [hsz]; omega) hv (fun k hk => by rw [hdata, write_row g samples j k hj hk, hr]) hext hextsz

theorem prefixOffs_le (b : Nat) : ∀ (l : List Nat), ∀ v ∈ prefixOffs b l, v ≤ b + l.sum := by
  intro l
  induction l generalizing b with
  | nil => intro v hv; simp [prefixOffs] at hv
  | cons a l ih =>
    intro v hv
    simp only [prefixOffs, List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp
    · have := ih (b + a) v hv; simp; omega

theorem le_sum_mem : ∀ (l : List Nat) (v : Nat), v ∈ l → v ≤ l.sum := by
  intro l
  induction l with
  | nil => intro v hv; simp at hv
  | cons a l ih =>
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp
    · have := ih v hv; simp; omega

theorem lens_sum : (g.lens samples).sum = ((g.payloads samples).flatten).length := by
  simp [lens, List.length_flatten]

theorem offs_le : ∀ v ∈ g.offs samples, v ≤ (g.write samples).size := by
  intro v hv
  have := prefixOffs_le _ _ v hv
  rw [write_size, ← lens_sum]; exact this

theorem lens_le : ∀ v ∈ g.lens samples, v ≤ (g.write samples).size := by
  intro v hv
  have : v ≤ (g.lens samples).sum := le_sum_mem _ _ hv
  rw [write_size, ← lens_sum]; omega

theorem arr_ext_facts (doc : Document) (hdata : doc.data = g.write samples) :
    (¬ (encVals 4 (g.offs samples)).length ≤ 4 → ∀ k, k < (encVals 4 (g.offs samples)).length →
      doc.data.get! (g.offStart + k) = (encVals 4 (g.offs samples)).getD k 0) ∧
    (¬ (encVals 4 (g.offs samples)).length ≤ 4 →
      g.offStart + (encVals 4 (g.offs samples)).length ≤ doc.data.size) ∧
    (¬ (encVals 4 (g.lens samples)).length ≤ 4 → ∀ k, k < (encVals 4 (g.lens samples)).length →
      doc.data.get! (g.cntStart + k) = (encVals 4 (g.lens samples)).getD k 0) ∧
    (¬ (encVals 4 (g.lens samples)).length ≤ 4 →
      g.cntStart + (encVals 4 (g.lens samples)).length ≤ doc.data.size) ∧
    (¬ (encVals 3 (List.replicate g.spp 16)).length ≤ 4 →
      ∀ k, k < (encVals 3 (List.replicate g.spp 16)).length →
      doc.data.get! (g.extStart + k) = (encVals 3 (List.replicate g.spp 16)).getD k 0) ∧
    (¬ (encVals 3 (List.replicate g.spp 16)).length ≤ 4 →
      g.extStart + (encVals 3 (List.replicate g.spp 16)).length ≤ doc.data.size) := by
  have hsz := write_size g samples
  rw [← hdata] at hsz
  have ho := offB_ext_length g samples
  have hc := cntB_ext_length g samples
  have hO : g.offB samples = encVals 4 (g.offs samples) := le32s_encVals _
  have hC : g.cntB samples = encVals 4 (g.lens samples) := le32s_encVals _
  have hB : g.bpsB = encVals 3 (List.replicate g.spp 16) := le16s_encVals _
  rw [hO] at ho; rw [hC] at hc
  refine ⟨fun hf k hk => ?_, fun hf => ?_, fun hf k hk => ?_, fun hf => ?_, fun hf k hk => ?_,
    fun hf => ?_⟩
  · rw [hdata, write_offExt g samples k (by rw [hO, extBytes, if_neg hf]; exact hk), hO, extBytes,
      if_neg hf]
  · rw [extBytes, if_neg hf] at ho
    rw [hsz]; simp only [payStart, cntStart]; omega
  · rw [hdata, write_cntExt g samples k (by rw [hC, extBytes, if_neg hf]; exact hk), hC, extBytes,
      if_neg hf]
  · rw [extBytes, if_neg hf] at hc
    rw [hsz]; simp only [payStart]; omega
  · rw [hdata, write_bpsExt g samples k (by rw [hB, extBytes, if_neg hf]; exact hk), hB, extBytes,
      if_neg hf]
  · have hb : (extBytes g.bpsB).length = (encVals 3 (List.replicate g.spp 16)).length := by
      rw [hB, extBytes, if_neg hf]
    rw [hsz]; simp only [payStart, cntStart, offStart]; omega

end GridCfg

end Dng

namespace Dng
namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

/-- Bounds under which the writer's output parses back. -/
structure Ok : Prop where
  w0 : 0 < g.w
  h0 : 0 < g.h
  w32 : g.w < 4294967296
  h32 : g.h < 4294967296
  spp1 : 1 ≤ g.spp
  spp16 : g.spp ≤ 16
  comp16 : g.comp < 65536
  rows0 : 0 < g.rows
  rows32 : g.rows < 4294967296
  tw0 : 0 < g.tw
  tl0 : 0 < g.tl
  tw32 : g.tw < 4294967296
  tl32 : g.tl < 4294967296
  n24 : g.rects.length < 1 <<< 24
  size32 : (g.write samples).size < 4294967296
  pix : g.w * g.h ≤ 1 <<< 30

def stripE : List Entry :=
  [aEntry 10 256 4 [g.w].length (encVals 4 [g.w]) 0,
   aEntry 22 257 4 [g.h].length (encVals 4 [g.h]) 0,
   aEntry 34 258 3 (List.replicate g.spp 16).length (encVals 3 (List.replicate g.spp 16)) g.extStart,
   aEntry 46 259 3 [g.comp].length (encVals 3 [g.comp]) 0,
   aEntry 58 262 3 [g.photo].length (encVals 3 [g.photo]) 0,
   aEntry 70 273 4 (g.offs samples).length (encVals 4 (g.offs samples)) g.offStart,
   aEntry 82 277 3 [g.spp].length (encVals 3 [g.spp]) 0,
   aEntry 94 278 4 [g.rows].length (encVals 4 [g.rows]) 0,
   aEntry 106 279 4 (g.lens samples).length (encVals 4 (g.lens samples)) g.cntStart]

def tileE : List Entry :=
  [aEntry 10 256 4 [g.w].length (encVals 4 [g.w]) 0,
   aEntry 22 257 4 [g.h].length (encVals 4 [g.h]) 0,
   aEntry 34 258 3 (List.replicate g.spp 16).length (encVals 3 (List.replicate g.spp 16)) g.extStart,
   aEntry 46 259 3 [g.comp].length (encVals 3 [g.comp]) 0,
   aEntry 58 262 3 [g.photo].length (encVals 3 [g.photo]) 0,
   aEntry 70 277 3 [g.spp].length (encVals 3 [g.spp]) 0,
   aEntry 82 322 4 [g.tw].length (encVals 4 [g.tw]) 0,
   aEntry 94 323 4 [g.tl].length (encVals 4 [g.tl]) 0,
   aEntry 106 324 4 (g.offs samples).length (encVals 4 (g.offs samples)) g.offStart,
   aEntry 118 325 4 (g.lens samples).length (encVals 4 (g.lens samples)) g.cntStart]

end GridCfg
end Dng
