import Dng.Proofs.TiffIfd
import Dng.Document

/-!
# The writer's IFD entry loop
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- One loop step over a row holding a writer entry. -/
theorem ifdLoop_step (doc : Document) (idx : UInt32) (start i : Nat) (l : List Nat)
    (st st' : ParsedIFD) (tag typ val : Nat)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (htyp : typ = 3 ∨ typ = 4) (htag : tag < 65536)
    (hsz : start + i * 12 + 12 ≤ doc.data.size)
    (hb : ∀ k, k < 12 → doc.data.get! (start + i * 12 + k) = (ifdEntry tag typ val).getD k 0)
    (happ : applyEntry doc idx st (wEntry (start + i * 12) tag typ) = .ok st') :
    forIn (i :: l) st (fun i st => do
      let pos := start + i * 12
      let e ← parseEntryRow doc pos 12 4
        { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
      if e.typeSize == 0 then pure (ForInStep.yield st)
      else do
        let st ← applyEntry doc idx st e
        pure (ForInStep.yield st)) =
    forIn l st' (fun i st => do
      let pos := start + i * 12
      let e ← parseEntryRow doc pos 12 4
        { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
      if e.typeSize == 0 then pure (ForInStep.yield st)
      else do
        let st ← applyEntry doc idx st e
        pure (ForInStep.yield st)) := by
  have hrow := parseEntryRow_ifdEntry doc (start + i * 12) tag typ val hbig htiff htyp htag hsz hb
  have hts : (wEntry (start + i * 12) tag typ).typeSize ≠ 0 := by
    show tiffTypeSize (UInt16.ofNat typ) ≠ 0
    rcases htyp with rfl | rfl <;> decide
  simp only [List.forIn_cons, hbig, Bool.false_eq_true, if_false]
  rw [hrow]
  simp only [bind, Except.bind, hts, beq_iff_eq, if_false, happ]
  rfl

/-- The writer's nine IFD rows drive the entry loop to this `ParsedIFD`. -/
theorem parseIFDEntries_writer (doc : Document) (idx : UInt32) (start w h comp n : Nat)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (hw : w < 4294967296) (hh : h < 4294967296) (hc : comp < 65536) (hn : n < 4294967296)
    (hsz : start + 108 ≤ doc.data.size)
    (hb0 : ∀ k, k < 12 → doc.data.get! (start + 0 * 12 + k) = (ifdEntry 256 4 w).getD k 0)
    (hb1 : ∀ k, k < 12 → doc.data.get! (start + 1 * 12 + k) = (ifdEntry 257 4 h).getD k 0)
    (hb2 : ∀ k, k < 12 → doc.data.get! (start + 2 * 12 + k) = (ifdEntry 258 3 16).getD k 0)
    (hb3 : ∀ k, k < 12 → doc.data.get! (start + 3 * 12 + k) = (ifdEntry 259 3 comp).getD k 0)
    (hb4 : ∀ k, k < 12 → doc.data.get! (start + 4 * 12 + k) = (ifdEntry 262 3 1).getD k 0)
    (hb5 : ∀ k, k < 12 → doc.data.get! (start + 5 * 12 + k) = (ifdEntry 273 4 8).getD k 0)
    (hb6 : ∀ k, k < 12 → doc.data.get! (start + 6 * 12 + k) = (ifdEntry 277 3 1).getD k 0)
    (hb7 : ∀ k, k < 12 → doc.data.get! (start + 7 * 12 + k) = (ifdEntry 278 4 h).getD k 0)
    (hb8 : ∀ k, k < 12 → doc.data.get! (start + 8 * 12 + k) = (ifdEntry 279 4 n).getD k 0)
    : ∃ st, parseIFDEntries doc idx start 12 4 9 {} = .ok st ∧
      st.image.width = (UInt64.ofNat w).toUInt32 ∧ st.image.height = (UInt64.ofNat h).toUInt32 ∧
      st.image.bitsPerSample = 16 ∧ st.image.compression = (UInt64.ofNat comp).toUInt16 ∧
      st.image.samplesPerPixel = 1 ∧ st.image.rowsPerStrip = (UInt64.ofNat h).toUInt32 ∧
      st.stripOffsets = #[8] ∧ st.stripByteCounts = #[UInt64.ofNat n] ∧
      st.hasWidth = true ∧ st.hasHeight = true ∧
      st.hasTileWidth = false ∧ st.image.planarConfiguration = 1 ∧ st.hasRows = true ∧
      st.jpegIfOffset = 0 ∧ st.exifIfdOffset = none ∧ st.subIFDs = #[] ∧
      st.image.predictor = 1 := by
  have u0 := wEntry_uintAt doc (start + 0 * 12) 256 4 w hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb0
  have u1 := wEntry_uintAt doc (start + 1 * 12) 257 4 h hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb1
  have u2 := wEntry_uintAt doc (start + 2 * 12) 258 3 16 hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb2
  have u3 := wEntry_uintAt doc (start + 3 * 12) 259 3 comp hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb3
  have u4 := wEntry_uintAt doc (start + 4 * 12) 262 3 1 hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb4
  have u5 := wEntry_uintAt doc (start + 5 * 12) 273 4 8 hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb5
  have u6 := wEntry_uintAt doc (start + 6 * 12) 277 3 1 hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb6
  have u7 := wEntry_uintAt doc (start + 7 * 12) 278 4 h hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb7
  have u8 := wEntry_uintAt doc (start + 8 * 12) 279 4 n hbig (by decide) (by first | (simp; omega) | simp) (by omega) hb8
  unfold parseIFDEntries
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [show (start + 0 * 12) = start + 0 * 12 from rfl]
  rw [ifdLoop_step doc idx start 0 _ _ _ 256 4 w hbig htiff (by decide) (by decide) (by omega) hb0 (applyEntry_width doc idx _ _ _ u0 hw)]
  rw [ifdLoop_step doc idx start 1 _ _ _ 257 4 h hbig htiff (by decide) (by decide) (by omega) hb1 (applyEntry_height doc idx _ _ _ u1 hh)]
  rw [ifdLoop_step doc idx start 2 _ _ _ 258 3 16 hbig htiff (by decide) (by decide) (by omega) hb2 (applyEntry_bps doc idx _ _ _ u2 (by decide))]
  rw [ifdLoop_step doc idx start 3 _ _ _ 259 3 comp hbig htiff (by decide) (by decide) (by omega) hb3 (applyEntry_comp doc idx _ _ _ u3 hc)]
  rw [ifdLoop_step doc idx start 4 _ _ _ 262 3 1 hbig htiff (by decide) (by decide) (by omega) hb4 (applyEntry_photometric doc idx _ _)]
  rw [ifdLoop_step doc idx start 5 _ _ _ 273 4 8 hbig htiff (by decide) (by decide) (by omega) hb5 (applyEntry_offsets doc idx _ _ _ (by omega) u5)]
  rw [ifdLoop_step doc idx start 6 _ _ _ 277 3 1 hbig htiff (by decide) (by decide) (by omega) hb6 (applyEntry_spp doc idx _ _ _ u6 (by decide))]
  rw [ifdLoop_step doc idx start 7 _ _ _ 278 4 h hbig htiff (by decide) (by decide) (by omega) hb7 (applyEntry_rows doc idx _ _ _ u7 hh)]
  rw [ifdLoop_step doc idx start 8 _ _ _ 279 4 n hbig htiff (by decide) (by decide) (by omega) hb8 (applyEntry_counts doc idx _ _ _ (by omega) u8)]
  refine ⟨_, rfl, ?_⟩
  simp only [List.forIn_nil]
  exact ⟨trivial, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem ifdEntry_length (t ty v : Nat) : (ifdEntry t ty v).length = 12 := by
  rw [ifdEntry_eq]; split <;> simp

theorem getD_flatMap12 {α : Type} (f : α → List UInt8) (hf : ∀ a, (f a).length = 12) :
    ∀ (E : List α) (i k : Nat) (hi : i < E.length), k < 12 →
      (E.flatMap f).getD (12 * i + k) 0 = (f E[i]).getD k 0 := by
  intro E
  induction E with
  | nil => intro i k hi; simp at hi
  | cons a E ih =>
    intro i k hi hk
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hf]; exact hk)]
    | succ i =>
      simp only [List.getElem_cons_succ]
      simp only [List.length_cons] at hi
      rw [← ih i k (by omega) hk]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hf]; omega), hf]
      congr 2
      omega

theorem get!_of_list (A : Array UInt8) (B : List UInt8) (j : Nat) (hj : j < B.length) :
    (⟨A ++ B.toArray⟩ : ByteArray).get! (A.size + j) = B.getD j 0 := by
  show (A ++ B.toArray)[A.size + j]! = _
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_append_right (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def writerEntries (w h comp n : Nat) : List (Nat × Nat × Nat) :=
  [(256, 4, w), (257, 4, h), (258, 3, 16), (259, 3, comp), (262, 3, 1),
   (273, 4, 8), (277, 3, 1), (278, 4, h), (279, 4, n)]

theorem tiffWrite_rows (w h comp pred : Nat) (samples : Array Nat) :
    ∀ i, (hi : i < 9) → ∀ k, k < 12 →
      (tiffWriteMono16 w h comp pred samples).get!
        (tiffIfdOff w h comp pred samples + 2 + i * 12 + k) =
      (ifdEntry ((writerEntries w h comp (tiffStrip w h comp pred samples).size)[i]'(by simp [writerEntries]; omega)).1
        ((writerEntries w h comp (tiffStrip w h comp pred samples).size)[i]'(by simp [writerEntries]; omega)).2.1
        ((writerEntries w h comp (tiffStrip w h comp pred samples).size)[i]'(by simp [writerEntries]; omega)).2.2).getD k 0 := by
  intro i hi k hk
  have hD := tiffWrite_data w h comp pred samples
  generalize tiffWriteMono16 w h comp pred samples = D at hD ⊢
  obtain ⟨arr⟩ := D
  simp only at hD
  subst hD
  have hL : (le32L (tiffIfdOff w h comp pred samples)).length = 4 := by simp [le32L, le16L]
  generalize hS : tiffStrip w h comp pred samples = S
  have hoff : tiffIfdOff w h comp pred samples = 8 + S.size + S.size % 2 := by
    rw [← hS]; rfl
  rw [hoff] at hL ⊢
  have hA : ((#[0x49, 0x49, 42, 0] : Array UInt8) ++ (le32L (8 + S.size + S.size % 2)).toArray
      ++ S.data).size = 8 + S.size := by simp [hL]
  have hpad : (if (S.size % 2 == 1) = true then ([0] : List UInt8) else []).length = S.size % 2 := by
    split <;> simp_all <;> omega
  have hflat := getD_flatMap12 (fun (x : Nat × Nat × Nat) => ifdEntry x.1 x.2.1 x.2.2)
    (fun a => ifdEntry_length _ _ _) (writerEntries w h comp S.size) i k
    (by simp [writerEntries]; omega) hk
  have hlen : ((writerEntries w h comp S.size).flatMap
      (fun (x : Nat × Nat × Nat) => ifdEntry x.1 x.2.1 x.2.2)).length = 108 := by
    simp [writerEntries, ifdEntry_length]
  rw [show 8 + S.size + S.size % 2 + 2 + i * 12 + k =
    ((#[0x49, 0x49, 42, 0] : Array UInt8) ++ (le32L (8 + S.size + S.size % 2)).toArray
      ++ S.data).size + (S.size % 2 + (2 + (12 * i + k))) by rw [hA]; omega]
  rw [show (writerEntries w h comp S.size).flatMap
      (fun (x : Nat × Nat × Nat) => ifdEntry x.1 x.2.1 x.2.2) =
      List.flatMap (fun x => ifdEntry x.fst x.2.fst x.2.snd)
        [(256, 4, w), (257, 4, h), (258, 3, 16), (259, 3, comp), (262, 3, 1), (273, 4, 8),
          (277, 3, 1), (278, 4, h), (279, 4, S.size)] from rfl] at hflat hlen
  rw [get!_of_list _ _ _ (by simp only [List.length_append, hpad, hlen]; simp [le16L, le32L]; omega)]
  rw [← hflat]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hpad]; omega), hpad,
    show S.size % 2 + (2 + (12 * i + k)) - S.size % 2 = 2 + (12 * i + k) by omega]
  rw [List.append_assoc, List.getElem?_append_right (by simp [le16L]),
    show (le16L 9).length = 2 by rfl, show 2 + (12 * i + k) - 2 = 12 * i + k by omega,
    List.getElem?_append_left (by rw [hlen]; omega)]

theorem tiffWrite_size (w h comp pred : Nat) (samples : Array Nat) :
    (tiffWriteMono16 w h comp pred samples).size = tiffIfdOff w h comp pred samples + 2 + 108 + 4 := by
  have hD := tiffWrite_data w h comp pred samples
  show (tiffWriteMono16 w h comp pred samples).data.size = _
  rw [hD]
  have hlen : ((writerEntries w h comp (tiffStrip w h comp pred samples).size).flatMap
      (fun (x : Nat × Nat × Nat) => ifdEntry x.1 x.2.1 x.2.2)).length = 108 := by
    simp [writerEntries, ifdEntry_length]
  simp only [writerEntries] at hlen
  simp [hlen, le32L, le16L, tiffIfdOff]
  split <;> simp_all <;> omega

/-- **The writer's IFD parses back.** On the writer's output the IFD entry
loop yields the geometry, compression and the single strip window the writer
recorded. -/
theorem parseIFDEntries_tiffWrite (doc : Document) (idx : UInt32) (w h comp pred : Nat)
    (samples : Array Nat)
    (hdata : doc.data = tiffWriteMono16 w h comp pred samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (hw : w < 4294967296) (hh : h < 4294967296) (hc : comp < 65536)
    (hn : (tiffStrip w h comp pred samples).size < 4294967296) :
    ∃ st, parseIFDEntries doc idx (tiffIfdOff w h comp pred samples + 2) 12 4 9 {} = .ok st ∧
      st.image.width = (UInt64.ofNat w).toUInt32 ∧ st.image.height = (UInt64.ofNat h).toUInt32 ∧
      st.image.bitsPerSample = 16 ∧ st.image.compression = (UInt64.ofNat comp).toUInt16 ∧
      st.image.samplesPerPixel = 1 ∧ st.image.rowsPerStrip = (UInt64.ofNat h).toUInt32 ∧
      st.stripOffsets = #[8] ∧
      st.stripByteCounts = #[UInt64.ofNat (tiffStrip w h comp pred samples).size] ∧
      st.hasWidth = true ∧ st.hasHeight = true ∧
      st.hasTileWidth = false ∧ st.image.planarConfiguration = 1 ∧ st.hasRows = true ∧
      st.jpegIfOffset = 0 ∧ st.exifIfdOffset = none ∧ st.subIFDs = #[] ∧
      st.image.predictor = 1 := by
  have R := tiffWrite_rows w h comp pred samples
  rw [← hdata] at R
  have hsz := tiffWrite_size w h comp pred samples
  rw [← hdata] at hsz
  exact parseIFDEntries_writer doc idx _ w h comp _ hbig htiff hw hh hc hn (by omega)
    (R 0 (by decide)) (R 1 (by decide)) (R 2 (by decide)) (R 3 (by decide)) (R 4 (by decide))
    (R 5 (by decide)) (R 6 (by decide)) (R 7 (by decide)) (R 8 (by decide))

end Dng
