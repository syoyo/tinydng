import Dng.Proofs.LjpegHeaderM
import Dng.Proofs.LjpegMultiRecon
import Dng.Proofs.LjpegEncDec

/-!
# End-to-end: `ljpegDecodeMulti ∘ ljpegEncodeMulti = le16Bytes`

Multi-component (interleaved, 1..16 components) lossless-JPEG round trip.
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem ljpegTbls_encInfoM (w h n pred : Nat) :
    ∀ (k i : Nat) (acc : Array HCode),
      ljpegTbls (encInfoM w h n pred) i k acc = some (acc ++ Array.replicate k encTable) := by
  intro k
  induction k with
  | zero => intro i acc; simp [ljpegTbls]
  | succ k ih =>
    intro i acc
    have ht : (encInfoM w h n pred).sosComps[i]!.2.1 = 0 := by
      by_cases hi : i < n
      · rw [getElem!_pos _ i (by simp [encInfoM, sosCompsM]; omega)]
        simp [encInfoM, sosCompsM]
      · rw [getElem!_neg _ i (by simp [encInfoM, sosCompsM]; omega)]
        rfl
    simp only [ljpegTbls, ht]
    simp only [encInfoM] at ih ⊢
    simp [encTable_built, ih]
    apply Array.toList_inj.mp
    simp [List.replicate_succ]

/-- The decoder's per-element Huffman lookup is constant when every table
is `encTable`. -/
theorem ljpegDiffsMulti_const (spp : Nat) (hspp : 0 < spp) (ent : ByteArray) :
    ∀ (l : List Nat) (p : Nat),
      ljpegDiffsMulti spp (Array.replicate spp encTable) ent l p = ljpegDiffs encTable ent l p := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons a l ih =>
    intro p
    have ht : (Array.replicate spp encTable)[a % spp]! = encTable := by
      rw [getElem!_pos _ _ (by simp; exact Nat.mod_lt _ hspp)]; simp
    simp only [ljpegDiffsMulti, ljpegDiffs, ht, ih]

theorem ljpegUpdMulti_info (w spp : Nat) (i1 i2 : JpegInfo) (hp : i1.precision = i2.precision)
    (hq : i1.predictor = i2.predictor) : ljpegUpdMulti w spp i1 = ljpegUpdMulti w spp i2 := by
  funext s k d
  simp only [ljpegUpdMulti, ljpegPredictor_info w i1 i2 hp hq]

theorem ljpegReconMulti_info (w spp : Nat) (i1 i2 : JpegInfo) (hp : i1.precision = i2.precision)
    (hq : i1.predictor = i2.predictor) : ljpegReconMulti w spp i1 = ljpegReconMulti w spp i2 := by
  funext l
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext s
    obtain ⟨k, d⟩ := a
    simp only [ljpegReconMulti, ljpegUpdMulti_info w spp i1 i2 hp hq, ih]

theorem zip_range_map {β : Type} (f : Nat → β) (l : List Nat) :
    l.zip (l.map f) = l.map (fun i => (i, f i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **Multi-component LJPEG encode/decode round trip.** For any `w x h` image
with `spp` (1..16) interleaved 16-bit components per pixel and any Annex-H
selector 1..7, the interleaved decoder returns exactly the little-endian bytes
of the samples the encoder was given. -/
theorem ljpegDecodeMulti_ljpegEncodeMulti (w h spp pred : Nat) (samples : Array Nat)
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hn1 : 1 ≤ spp) (hn16 : spp ≤ 16) (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hs : samples.size = w * h * spp) (hval : ∀ i, i < samples.size → samples[i]! < 65536) :
    ljpegDecodeMulti (ljpegEncodeMulti w h spp pred samples) w h spp = some (le16Bytes samples) := by
  unfold ljpegEncodeMulti
  generalize hB : encBitsMulti w h spp pred samples = B
  generalize hd : (⟨(encHeaderM w h spp pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9]).toArray⟩
    : ByteArray) = d
  have hL := encHeaderM_length w h spp pred
  have hsz : d.size = 58 + 5 * spp + (stuffBytes (packBytes B)).length + 2 := by
    rw [← hd]
    show (encHeaderM w h spp pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9]).toArray.size = _
    simp [hL]; omega
  have hget : ∀ k, k < 58 + 5 * spp → d[k]! = (encHeaderM w h spp pred).getD k 0 := by
    intro k hk
    rw [getElem!_pos d k (by omega)]
    subst hd
    show (encHeaderM w h spp pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9])[k]'(by simp [hL]; omega) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_append, hL, show k < 58 + 5 * spp by omega]
  have hparse := parseJpeg_encHeaderM d w h spp pred hw hw2 hh2 hn1 hn16 hp1 hp7 (by omega) hget
  have hent : entropyStream d (58 + 5 * spp) = some ⟨(packBytes B).toArray⟩ := by
    have := entropyStream_encoded (encHeaderM w h spp pred) (packBytes B)
    rw [hL, hd] at this
    exact this
  have h0 : d[0]!.toNat = 0xFF := by
    rw [hget 0 (by omega), hdr_L0 w h spp pred 0 (by omega)]; rfl
  have h1 : d[1]!.toNat = 0xD8 := by
    rw [hget 1 (by omega), hdr_L0 w h spp pred 1 (by omega)]; rfl
  have hsc : (encInfoM w h spp pred).sosComps.size = spp := by simp [encInfoM, sosCompsM]
  have hparams : ljpegMultiParams d w h spp =
      some (encInfoM w h spp pred, Array.replicate spp encTable, ⟨(packBytes B).toArray⟩) := by
    unfold ljpegMultiParams
    simp only [hparse, h0, h1, hsc]
    have ht := ljpegTbls_encInfoM w h spp pred spp 0 #[]
    simp only [Array.empty_append] at ht
    simp only [encInfoM] at ht
    simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh, show ¬ d.size < 2 by omega,
      show spp ≠ 0 by omega, ht, encInfoM, hent]
  -- entropy layer
  have hspp : 0 < spp := by omega
  let info16 : JpegInfo := { precision := 16, predictor := pred }
  let res := encResidualMulti w (w * h) spp pred samples
  have hBdef : B = ((List.range (w * h * spp)).map res).flatMap encResidualBits := by
    rw [← hB]; rfl
  have hstream := streamHolds_encode B ((List.range (w * h * spp)).map res) 0
    (by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      exact ljpegResidual_range _ _ _ _)
    (fun i hi => by rw [hBdef]; simp [List.getElem?_eq_getElem hi])
    (by simp [hBdef])
  simp only [Nat.zero_add] at hstream
  rw [← hBdef] at hstream
  have hdiffs : ljpegDiffsMulti spp (Array.replicate spp encTable) ⟨(packBytes B).toArray⟩
      (List.range (w * h * spp)) 0 = some ((List.range (w * h * spp)).map res, B.length) := by
    rw [ljpegDiffsMulti_const spp hspp]
    exact ljpegDiffs_of_stream encTable _ _ _ 0 _ (by simp) hstream
  -- reconstruction layer
  have hrecon := mInv_fold w (w * h) spp info16 samples hw (fun i hi => hval i (by omega))
    (w * h * spp) 0 _ (by omega) (mInv_init (w * h) spp samples)
  simp only [Nat.zero_add] at hrecon
  have hout := mInv_out (w * h) spp samples (by rw [hs]) _ hrecon
  unfold ljpegDecodeMulti
  simp only [hparams, ljpegMultiScan_eq_spec, hdiffs, Option.map_some]
  rw [ljpegReconMulti_info w spp (encInfoM w h spp pred) info16 rfl rfl, zip_range_map]
  have hpl : (packBytes B).length = (B.length + 7) / 8 := by simp [packBytes]
  have hps : ({ data := (packBytes B).toArray } : ByteArray).size = (B.length + 7) / 8 := by
    show (packBytes B).toArray.size = _; simp [hpl]
  have c1 : ¬ (B.length > (B.length + 7) / 8 * 8) := by omega
  have c2 : ¬ ((B.length + 7) / 8 * 8 - B.length > 7) := by omega
  simp only [hps]
  simp only [bind, Option.bind_some, c1, c2, decide_false, Bool.or_false, Bool.false_eq_true,
    if_false, pure, Option.some.injEq]
  rw [List.range_eq_range']
  exact hout

/-- Through the runtime dispatcher (`spp ≥ 2` takes the interleaved path). -/
theorem ljpegDecodeBytes_ljpegEncodeMulti (w h spp pred : Nat) (samples : Array Nat)
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hn2 : 2 ≤ spp) (hn16 : spp ≤ 16) (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hs : samples.size = w * h * spp) (hval : ∀ i, i < samples.size → samples[i]! < 65536) :
    ljpegDecodeBytes (ljpegEncodeMulti w h spp pred samples) w h spp = some (le16Bytes samples) := by
  unfold ljpegDecodeBytes
  rw [if_neg (by simp; omega)]
  exact ljpegDecodeMulti_ljpegEncodeMulti w h spp pred samples hw hh hw2 hh2 (by omega) hn16
    hp1 hp7 hs hval

end Dng
