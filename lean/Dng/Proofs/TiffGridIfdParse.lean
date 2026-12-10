import Dng.Proofs.TiffGridParse

/-!
# Grid writer: the IFD entry loop yields the written geometry
-/

set_option linter.unusedSimpArgs false

namespace Dng
namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

theorem ofNat_lt_u32 (v : Nat) (h : v < 4294967296) : (UInt64.ofNat v).toUInt32.toNat = v := by
  simp [UInt64.toNat_ofNat']; omega

theorem ofNat_lt_u16 (v : Nat) (h : v < 65536) : (UInt64.ofNat v).toUInt16.toNat = v := by
  simp [UInt64.toNat_ofNat']; omega

/-- Facts about each of the rows a strip-layout IFD contains. -/
theorem strip_rows (doc : Document) (idx : UInt32) (hok : g.Ok samples)
    (hdata : doc.data = g.write samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false) (ht : g.tiled = false) :
    (∀ i ∈ List.range 9, parseEntryRow doc (10 + i * 12) 12 4
        { data := doc.data, pos := 10 + i * 12, endian := .little } = .ok ((g.stripE samples)[i]!) ∧
      ((g.stripE samples)[i]!).typeSize ≠ 0) ∧
    (g.stripE samples).foldlM (applyEntry doc idx) {} = .ok
      { ({} : ParsedIFD) with
        image := { ({} : ParsedIFD).image with
          width := (UInt64.ofNat g.w).toUInt32, height := (UInt64.ofNat g.h).toUInt32,
          bitsPerSample := 16, compression := (UInt64.ofNat g.comp).toUInt16,
          samplesPerPixel := (UInt64.ofNat g.spp).toUInt16,
          rowsPerStrip := (UInt64.ofNat g.rows).toUInt32 },
        hasWidth := true, hasHeight := true, hasBps := true, hasCompression := true,
        hasSpp := true, hasRows := true,
        stripOffsets := (g.offs samples).toArray.map UInt64.ofNat,
        stripByteCounts := (g.lens samples).toArray.map UInt64.ofNat } := by
  have hn : g.nE = 9 := by simp [nE, ht]
  have hsz := hok.size32
  have hps := pre_length g samples
  have hwsz := write_size g samples
  have hcs : g.cntStart + g.arrLen ≤ g.payStart := by simp only [payStart]; omega
  have hos : g.offStart ≤ g.cntStart := by simp only [cntStart]; omega
  have hes : g.extStart ≤ g.offStart := by simp only [offStart]; omega
  obtain ⟨xo1, xo2, xc1, xc2, xb1, xb2⟩ := arr_ext_facts g samples doc hdata
  have hof := offs_length g samples
  have hle := lens_length g samples
  have hn24 := hok.n24
  have hn24' : g.rects.length < 4294967296 := by simp at hn24; omega
  have fit3 := fun x => encVals_single_fit 3 x (Or.inl rfl)
  have fit4 := fun x => encVals_single_fit 4 x (Or.inr rfl)
  obtain ⟨p0, t0, u0, -⟩ := gridRowAt g samples doc hdata hbig htiff 0 (by omega) 256 4 0 [g.w]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.w32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p1, t1, u1, -⟩ := gridRowAt g samples doc hdata hbig htiff 1 (by omega) 257 4 0 [g.h]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.h32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p2, t2, u2, -⟩ := gridRowAt g samples doc hdata hbig htiff 2 (by omega) 258 3 g.extStart
    (List.replicate g.spp 16)
    (by simp [row, ents, ht, le16s_encVals, bpsB]) (Or.inl rfl) (by decide)
    (by simp; have := hok.spp16; omega) (by omega) (by simp) xb1 xb2
  obtain ⟨p3, t3, u3, -⟩ := gridRowAt g samples doc hdata hbig htiff 3 (by omega) 259 3 0 [g.comp]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.comp16) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p4, t4, -, -⟩ := gridRowAt g samples doc hdata hbig htiff 4 (by omega) 262 3 0 [g.photo]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp [photo]; split <;> decide) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p5, t5, -, r5⟩ := gridRowAt g samples doc hdata hbig htiff 5 (by omega) 273 4 g.offStart
    (g.offs samples)
    (by simp [row, ents, ht, le32s_encVals, offB, hof]) (Or.inr rfl) (by decide) (by omega)
    (by omega) (fun v hv => by have := offs_le g samples v hv; simp; omega) xo1 xo2
  obtain ⟨p6, t6, u6, -⟩ := gridRowAt g samples doc hdata hbig htiff 6 (by omega) 277 3 0 [g.spp]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp; have := hok.spp16; omega) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p7, t7, u7, -⟩ := gridRowAt g samples doc hdata hbig htiff 7 (by omega) 278 4 0 [g.rows]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.rows32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p8, t8, -, r8⟩ := gridRowAt g samples doc hdata hbig htiff 8 (by omega) 279 4 g.cntStart
    (g.lens samples)
    (by simp [row, ents, ht, le32s_encVals, cntB, hle]) (Or.inr rfl) (by decide) (by omega)
    (by omega) (fun v hv => by have := lens_le g samples v hv; simp; omega) xc1 xc2
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_range] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simpa [stripE] using p0, by simpa [stripE] using t0⟩
    · exact ⟨by simpa [stripE] using p1, by simpa [stripE] using t1⟩
    · exact ⟨by simpa [stripE] using p2, by simpa [stripE] using t2⟩
    · exact ⟨by simpa [stripE] using p3, by simpa [stripE] using t3⟩
    · exact ⟨by simpa [stripE] using p4, by simpa [stripE] using t4⟩
    · exact ⟨by simpa [stripE] using p5, by simpa [stripE] using t5⟩
    · exact ⟨by simpa [stripE] using p6, by simpa [stripE] using t6⟩
    · exact ⟨by simpa [stripE] using p7, by simpa [stripE] using t7⟩
    · exact ⟨by simpa [stripE] using p8, by simpa [stripE] using t8⟩
  · simp only [stripE, List.foldlM_cons, List.foldlM_nil, List.length_singleton,
      List.length_replicate] at *
    rw [applyA_width _ _ _ _ _ _ g.w (by simpa using u0 0 (by simp)) hok.w32]; simp only [bind, Except.bind]
    rw [applyA_height _ _ _ _ _ _ g.h (by simpa using u1 0 (by simp)) hok.h32]; simp only [bind, Except.bind]
    rw [applyA_bps _ _ _ _ _ _ g.spp (by have := hok.spp1; omega) (by have := hok.spp16; omega)
      (by simpa using u2 0 (by have := hok.spp1; simp; omega))]; simp only [bind, Except.bind]
    rw [applyA_comp _ _ _ _ _ _ g.comp (by simpa using u3 0 (by simp)) hok.comp16]; simp only [bind, Except.bind]
    rw [applyA_photo _ _ _ _ _ _]; simp only [bind, Except.bind]
    rw [(applyA_arr _ _ _ _ _ 273 (g.offs samples) _ (r5 (by omega) idx)).1 rfl]; simp only [bind, Except.bind]
    rw [applyA_spp _ _ _ _ _ _ g.spp (by simpa using u6 0 (by simp)) (by have := hok.spp16; omega)]
    simp only [bind, Except.bind]
    rw [applyA_rows _ _ _ _ _ _ g.rows (by simpa using u7 0 (by simp)) hok.rows32]; simp only [bind, Except.bind]
    rw [(applyA_arr _ _ _ _ _ 279 (g.lens samples) _ (r8 (by omega) idx)).2.1 rfl]
    rfl

/-- Facts about each of the rows a tile-layout IFD contains. -/
theorem tile_rows (doc : Document) (idx : UInt32) (hok : g.Ok samples)
    (hdata : doc.data = g.write samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false) (ht : g.tiled = true) :
    (∀ i ∈ List.range 10, parseEntryRow doc (10 + i * 12) 12 4
        { data := doc.data, pos := 10 + i * 12, endian := .little } = .ok ((g.tileE samples)[i]!) ∧
      ((g.tileE samples)[i]!).typeSize ≠ 0) ∧
    (g.tileE samples).foldlM (applyEntry doc idx) {} = .ok
      { ({} : ParsedIFD) with
        image := { ({} : ParsedIFD).image with
          width := (UInt64.ofNat g.w).toUInt32, height := (UInt64.ofNat g.h).toUInt32,
          bitsPerSample := 16, compression := (UInt64.ofNat g.comp).toUInt16,
          samplesPerPixel := (UInt64.ofNat g.spp).toUInt16,
          tileWidth := (UInt64.ofNat g.tw).toUInt32, tileLength := (UInt64.ofNat g.tl).toUInt32 },
        hasWidth := true, hasHeight := true, hasBps := true, hasCompression := true,
        hasSpp := true, hasTileWidth := true, hasTileLength := true,
        tileOffsets := (g.offs samples).toArray.map UInt64.ofNat,
        tileByteCounts := (g.lens samples).toArray.map UInt64.ofNat } := by
  have hn : g.nE = 10 := by simp [nE, ht]
  have hsz := hok.size32
  have hps := pre_length g samples
  have hwsz := write_size g samples
  have hcs : g.cntStart + g.arrLen ≤ g.payStart := by simp only [payStart]; omega
  have hos : g.offStart ≤ g.cntStart := by simp only [cntStart]; omega
  have hes : g.extStart ≤ g.offStart := by simp only [offStart]; omega
  obtain ⟨xo1, xo2, xc1, xc2, xb1, xb2⟩ := arr_ext_facts g samples doc hdata
  have hof := offs_length g samples
  have hle := lens_length g samples
  have hn24 := hok.n24
  have hn24' : g.rects.length < 4294967296 := by simp at hn24; omega
  have fit3 := fun x => encVals_single_fit 3 x (Or.inl rfl)
  have fit4 := fun x => encVals_single_fit 4 x (Or.inr rfl)
  obtain ⟨p0, t0, u0, -⟩ := gridRowAt g samples doc hdata hbig htiff 0 (by omega) 256 4 0 [g.w]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.w32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p1, t1, u1, -⟩ := gridRowAt g samples doc hdata hbig htiff 1 (by omega) 257 4 0 [g.h]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.h32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p2, t2, u2, -⟩ := gridRowAt g samples doc hdata hbig htiff 2 (by omega) 258 3 g.extStart
    (List.replicate g.spp 16)
    (by simp [row, ents, ht, le16s_encVals, bpsB]) (Or.inl rfl) (by decide)
    (by simp; have := hok.spp16; omega) (by omega) (by simp) xb1 xb2
  obtain ⟨p3, t3, u3, -⟩ := gridRowAt g samples doc hdata hbig htiff 3 (by omega) 259 3 0 [g.comp]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.comp16) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p4, t4, -, -⟩ := gridRowAt g samples doc hdata hbig htiff 4 (by omega) 262 3 0 [g.photo]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp [photo]; split <;> decide) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p5, t5, u5, -⟩ := gridRowAt g samples doc hdata hbig htiff 5 (by omega) 277 3 0 [g.spp]
    (by simp [row, ents, ht, le16s_encVals]) (Or.inl rfl) (by decide) (by simp) (by decide)
    (by simp; have := hok.spp16; omega) (fun h => absurd (fit3 _) h) (fun h => absurd (fit3 _) h)
  obtain ⟨p6, t6, u6, -⟩ := gridRowAt g samples doc hdata hbig htiff 6 (by omega) 322 4 0 [g.tw]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.tw32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p7, t7, u7, -⟩ := gridRowAt g samples doc hdata hbig htiff 7 (by omega) 323 4 0 [g.tl]
    (by simp [row, ents, ht, le32s_encVals]) (Or.inr rfl) (by decide) (by simp) (by decide)
    (by simp; exact hok.tl32) (fun h => absurd (fit4 _) h) (fun h => absurd (fit4 _) h)
  obtain ⟨p8, t8, -, r8⟩ := gridRowAt g samples doc hdata hbig htiff 8 (by omega) 324 4 g.offStart
    (g.offs samples)
    (by simp [row, ents, ht, le32s_encVals, offB, hof]) (Or.inr rfl) (by decide) (by omega)
    (by omega) (fun v hv => by have := offs_le g samples v hv; simp; omega) xo1 xo2
  obtain ⟨p9, t9, -, r9⟩ := gridRowAt g samples doc hdata hbig htiff 9 (by omega) 325 4 g.cntStart
    (g.lens samples)
    (by simp [row, ents, ht, le32s_encVals, cntB, hle]) (Or.inr rfl) (by decide) (by omega)
    (by omega) (fun v hv => by have := lens_le g samples v hv; simp; omega) xc1 xc2
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_range] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simpa [tileE] using p0, by simpa [tileE] using t0⟩
    · exact ⟨by simpa [tileE] using p1, by simpa [tileE] using t1⟩
    · exact ⟨by simpa [tileE] using p2, by simpa [tileE] using t2⟩
    · exact ⟨by simpa [tileE] using p3, by simpa [tileE] using t3⟩
    · exact ⟨by simpa [tileE] using p4, by simpa [tileE] using t4⟩
    · exact ⟨by simpa [tileE] using p5, by simpa [tileE] using t5⟩
    · exact ⟨by simpa [tileE] using p6, by simpa [tileE] using t6⟩
    · exact ⟨by simpa [tileE] using p7, by simpa [tileE] using t7⟩
    · exact ⟨by simpa [tileE] using p8, by simpa [tileE] using t8⟩
    · exact ⟨by simpa [tileE] using p9, by simpa [tileE] using t9⟩
  · simp only [tileE, List.foldlM_cons, List.foldlM_nil, List.length_singleton,
      List.length_replicate] at *
    rw [applyA_width _ _ _ _ _ _ g.w (by simpa using u0 0 (by simp)) hok.w32]; simp only [bind, Except.bind]
    rw [applyA_height _ _ _ _ _ _ g.h (by simpa using u1 0 (by simp)) hok.h32]; simp only [bind, Except.bind]
    rw [applyA_bps _ _ _ _ _ _ g.spp (by have := hok.spp1; omega) (by have := hok.spp16; omega)
      (by simpa using u2 0 (by have := hok.spp1; simp; omega))]; simp only [bind, Except.bind]
    rw [applyA_comp _ _ _ _ _ _ g.comp (by simpa using u3 0 (by simp)) hok.comp16]; simp only [bind, Except.bind]
    rw [applyA_photo _ _ _ _ _ _]; simp only [bind, Except.bind]
    rw [applyA_spp _ _ _ _ _ _ g.spp (by simpa using u5 0 (by simp)) (by have := hok.spp16; omega)]
    simp only [bind, Except.bind]
    rw [applyA_tw _ _ _ _ _ _ g.tw (by simpa using u6 0 (by simp)) hok.tw32]; simp only [bind, Except.bind]
    rw [applyA_tl _ _ _ _ _ _ g.tl (by simpa using u7 0 (by simp)) hok.tl32]; simp only [bind, Except.bind]
    rw [(applyA_arr _ _ _ _ _ 324 (g.offs samples) _ (r8 (by omega) idx)).2.2.1 rfl]
    simp only [bind, Except.bind]
    rw [(applyA_arr _ _ _ _ _ 325 (g.lens samples) _ (r9 (by omega) idx)).2.2.2 rfl]
    rfl

end GridCfg
end Dng
