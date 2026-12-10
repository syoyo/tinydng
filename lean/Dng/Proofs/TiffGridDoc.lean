import Dng.Proofs.TiffGridSegs
import Dng.Proofs.TiffWrite

/-!
# Grid writer: the IFD at offset 8 parses to the written image
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem parseIFD_of (doc : Document) (idx : UInt32) (nE : Nat) (L : List Entry) (R : ParsedIFD)
    (segs : Array Segment)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (hnE : nE ≤ 4096) (hL : L.length = nE)
    (hsz : 10 + nE * 12 + 4 ≤ doc.data.size)
    (hc0 : doc.data.get! 8 = UInt8.ofNat (nE % 256)) (hc1 : doc.data.get! 9 = UInt8.ofNat (nE / 256))
    (hnx : ∀ k, k < 4 → doc.data.get! (10 + 12 * nE + k) = 0)
    (hrows : ∀ i ∈ List.range nE, parseEntryRow doc (10 + i * 12) 12 4
        { data := doc.data, pos := 10 + i * 12, endian := .little } = .ok (L[i]!) ∧
      (L[i]!).typeSize ≠ 0)
    (hfold : L.foldlM (applyEntry doc idx) {} = .ok R)
    (hex : R.exifIfdOffset = none) (hw : R.hasWidth = true) (hh : R.hasHeight = true)
    (hseg : buildSegments doc idx { R with nextIFD := 0 } = .ok segs) :
    parseIFD doc 8 idx = .ok { R with nextIFD := 0, image := { R.image with
      bitsPerSampleDecoded := R.image.bitsPerSample, segments := segs,
      jpegByteCount := R.jpegIfByteCount } } := by
  have hrd : ({ data := doc.data, pos := 8 } : Reader).readU16 =
      some (UInt16.ofNat nE, { data := doc.data, pos := 8 + 2 }) := by
    simp only [Reader.readU16, Reader.readBytes, show 8 + 2 ≤ doc.data.size by omega, dif_pos]
    have h0 := extract_get! doc.data 8 (8 + 2) 0 (by omega) (by omega)
    have h1 := extract_get! doc.data 8 (8 + 2) 1 (by omega) (by omega)
    simp only [Nat.add_zero] at h0
    simp only [Reader.u16From, h0, h1, hc0, hc1]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    apply UInt16.toNat_inj.mp
    have hor : nE % 256 ||| (nE / 256 % 256) <<< 8 = nE := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, or_pow_mul _ _ _ (by omega)]; omega
    simp [UInt16.toNat_ofNat', UInt8.toNat_ofNat]
    have hb : (nE / 256 % 256) <<< 8 % 65536 = (nE / 256 % 256) <<< 8 :=
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
    rw [hb, hor]; omega
  have hloop : parseIFDEntries doc idx (8 + 2) 12 4 nE {} = .ok R := by
    unfold parseIFDEntries
    rw [show 8 + 2 = 10 from rfl]
    rw [entriesLoop_fold doc idx 10 (fun i => L[i]!) hbig (List.range nE) {} hrows]
    rw [← hfold]
    congr 1
    apply List.ext_getElem (by simp [hL])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  have hnext : (decU32 false (doc.data.extract (8 + 2 + nE * 12) (8 + 2 + nE * 12 + 4)) 0).toNat = 0 := by
    rw [decU32_le]
    have e : ∀ j, j < 4 → ((doc.data.extract (8 + 2 + nE * 12) (8 + 2 + nE * 12 + 4)).get! j).toNat = 0 := by
      intro j hj
      rw [extract_get! _ _ _ _ (by omega) (by omega),
        show 8 + 2 + nE * 12 + j = 10 + 12 * nE + j by omega, hnx j hj]; rfl
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  cases R
  simp only at hex hw hh
  subst hex hw hh
  have hU : (UInt16.ofNat nE).toNat = nE := by simp [UInt16.toNat_ofNat']; omega
  unfold parseIFD
  simp only [hbig, htiff, Bool.false_eq_true, if_false, hrd, hU]
  simp only [show ¬ 8 ≥ doc.data.size by omega, show ¬ nE > 4096 by omega,
    show ¬ 8 + 2 + nE * 12 + 4 > doc.data.size by omega, hloop,
    if_false, bind, Except.bind, pure, Except.pure]
  simp only [hnext]
  rw [if_pos (show (true && true) = true from rfl), hseg]

end Dng

namespace Dng
namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

def baseSt (nx : Nat) : ParsedIFD := if g.tiled then g.tileSt samples nx else g.stripSt samples nx

def segsL : List Segment :=
  if g.tiled then
    (List.range (ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl)).map
      (tileSegment (g.tileSt samples 0) (g.tileSt samples 0).image g.w g.h g.tw g.tl
        (ceilDivU64 g.w g.tw) (ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl))
  else
    (List.range (ceilDivU64 g.h g.rows)).map
      (stripSegment (g.stripSt samples 0) (g.stripSt samples 0).image g.h g.rows
        (ceilDivU64 g.h g.rows))

def ifdSt : ParsedIFD :=
  { g.baseSt samples 0 with image := { (g.baseSt samples 0).image with
      bitsPerSampleDecoded := 16, segments := (g.segsL samples).toArray, jpegByteCount := 0 } }

theorem count_bytes (doc : Document) (hdata : doc.data = g.write samples) (hn : g.nE < 256) :
    doc.data.get! 8 = UInt8.ofNat (g.nE % 256) ∧ doc.data.get! 9 = UInt8.ofNat (g.nE / 256) := by
  have h0 := write_count g samples 0 (by decide)
  have h1 := write_count g samples 1 (by decide)
  rw [hdata]
  refine ⟨?_, ?_⟩
  · rw [h0]; simp [le16L]
  · rw [show 9 = 8 + 1 from rfl, h1]; simp [le16L, Nat.div_eq_of_lt hn]

theorem parseIFD_grid (doc : Document) (idx : UInt32) (hok : g.Ok samples)
    (hdata : doc.data = g.write samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false) :
    parseIFD doc 8 idx = .ok (g.ifdSt samples) := by
  have hsz := write_size g samples
  have hps := payStart_ge g
  rw [← hdata] at hsz
  have hnx := fun k hk => (show doc.data.get! (10 + 12 * g.nE + k) = 0 by
    rw [hdata]; exact write_next g samples k hk)
  cases ht : g.tiled
  · have hn : g.nE = 9 := by simp [nE, ht]
    obtain ⟨hc0, hc1⟩ := count_bytes g samples doc hdata (by omega)
    obtain ⟨hrows, hfold⟩ := strip_rows g samples doc idx hok hdata hbig htiff ht
    rw [hn] at hc0 hc1 hnx
    have := parseIFD_of doc idx 9 (g.stripE samples) _ _ hbig htiff (by decide) rfl (by omega)
      hc0 hc1 hnx hrows hfold rfl rfl rfl (buildSegments_strip g samples doc idx hok hdata ht 0)
    rw [this]
    simp only [ifdSt, baseSt, segsL, ht]
    rfl
  · have hn : g.nE = 10 := by simp [nE, ht]
    obtain ⟨hc0, hc1⟩ := count_bytes g samples doc hdata (by omega)
    obtain ⟨hrows, hfold⟩ := tile_rows g samples doc idx hok hdata hbig htiff ht
    rw [hn] at hc0 hc1 hnx
    have := parseIFD_of doc idx 10 (g.tileE samples) _ _ hbig htiff (by decide) rfl (by omega)
      hc0 hc1 hnx hrows hfold rfl rfl rfl (buildSegments_tile g samples doc idx hok hdata ht 0)
    rw [this]
    simp only [ifdSt, baseSt, segsL, ht]
    rfl

end GridCfg
end Dng

namespace Dng
namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

theorem write_hdr (k : Nat) (hk : k < 8) :
    (g.write samples).get! k = ([(0x49 : UInt8), 0x49, 42, 0] ++ le32L 8).getD k 0 := by
  have hps := payStart_ge g
  rw [write_get_pre g samples _ (by omega), pre_eq, ← List.append_assoc]
  exact getD_app_l _ _ _ (by simp [le32L, le16L]; omega)

theorem parseHeader_grid :
    parseHeader (g.write samples) = .ok { bigEndian := false, bigtiff := false, firstIfd := 8 } := by
  have hsz := write_size g samples
  have hps := payStart_ge g
  apply parseHeader_le _ 8 (by omega) (by decide) <;>
    (rw [write_hdr g samples _ (by decide)]; rfl)

theorem parseDocument_grid (hok : g.Ok samples) :
    ∃ doc, parseDocument (g.write samples) = .ok doc ∧ doc.data = g.write samples ∧
      doc.bigEndian = false ∧ doc.images = #[(g.ifdSt samples).image] := by
  have hsz := write_size g samples
  have hps := payStart_ge g
  have hhdr := parseHeader_grid g samples
  generalize hD : g.write samples = data at hhdr hsz ⊢
  let base : Document := { data, bigEndian := false, bigtiff := false }
  have hpi := parseIFD_grid g samples base 0 hok hD.symm rfl rfl
  have hsub : (g.ifdSt samples).subIFDs = #[] := by
    simp only [ifdSt, baseSt]; split <;> rfl
  have hnx : (g.ifdSt samples).nextIFD = 0 := by
    simp only [ifdSt, baseSt]; split <;> rfl
  have hhw : (g.ifdSt samples).hasWidth = true := by
    simp only [ifdSt, baseSt]; split <;> rfl
  have hhh : (g.ifdSt samples).hasHeight = true := by
    simp only [ifdSt, baseSt]; split <;> rfl
  unfold parseDocument
  simp only [hhdr, bind, Except.bind, pure, Except.pure]
  simp only [bne_iff_ne, ne_eq, show (8 : Nat) ≠ 0 by decide, not_false_eq_true, if_true]
  rw [show data.size + 2049 = (data.size + 2047) + 1 + 1 by omega]
  unfold parseDocumentLoop
  unfold parseDocumentStep
  simp [enqueue, show ¬ 8 ≥ data.size by omega]
  have hpi' : parseIFD { data := data } 8 0 = .ok (g.ifdSt samples) := hpi
  rw [hpi']
  simp only [stepFinish, enqueueSubIFDs, hsub, hnx, hhw, hhh]
  rw [show data.size + 2048 = (data.size + 2047) + 1 by omega]
  simp only [bind, Except.bind, hsub, hnx, hhw, hhh]
  simp [enqueue]
  simp only [pure, Except.pure]
  rw [parseDocumentLoop.eq_def]
  simp only [parseDocumentStep]
  simp [pure, Except.pure, bind, Except.bind]

end GridCfg
end Dng
