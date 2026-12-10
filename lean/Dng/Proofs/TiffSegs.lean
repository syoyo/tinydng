import Dng.Proofs.TiffIfdLoop
import Dng.Geometry

/-!
# The writer's single-strip segment table
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- A single full-image strip at `off` holding `n` bytes. -/
def oneStrip (img : ImageInfo) (off n : UInt64) : Segment :=
  { offset := off, byteCount := n, index := 0, x := 0, y := 0, w := img.width,
    h := img.height, plane := 0, kind := .strip }

theorem buildSegments_oneStrip (doc : Document) (idx : UInt32) (st : ParsedIFD) (off n : UInt64)
    (hW : st.hasWidth = true) (hH : st.hasHeight = true)
    (hw0 : st.image.width ≠ 0) (hh0 : st.image.height ≠ 0)
    (hspp : st.image.samplesPerPixel = 1) (hpl : st.image.planarConfiguration = 1)
    (hbig : st.image.width.toNat * st.image.height.toNat ≤ 1 <<< 30)
    (htw : st.hasTileWidth = false) (hrows : st.hasRows = true)
    (hrps : st.image.rowsPerStrip = st.image.height)
    (hso : st.stripOffsets = #[off]) (hsc : st.stripByteCounts = #[n])
    (hfit : off.toNat + n.toNat ≤ doc.data.size) :
    buildSegments doc idx st = .ok #[oneStrip st.image off n] := by
  have hh0' : st.image.height.toNat ≠ 0 := by
    intro h; apply hh0; exact UInt32.toNat_inj.mp (by simpa using h)
  unfold buildSegments buildSegmentsDispatch buildStripSegments
  simp [hW, hH, hw0, hh0, hspp, hpl, htw, hrows, hrps, hso, hsc, show ¬ (1 <<< 30 < st.image.width.toNat * st.image.height.toNat) by omega, ceilDivU64, hh0']
  have hd : st.image.height.toNat / st.image.height.toNat = 1 := Nat.div_self (by omega)
  rw [if_neg (by simp at hbig ⊢; omega), hd, if_pos rfl]
  unfold pushSegmentChecked stripSegment
  simp [hso, hsc, show ¬ off.toNat > doc.data.size by omega,
    show ¬ n.toNat > doc.data.size - off.toNat by omega, oneStrip]
  rw [if_neg hh0', UInt32.ofNat_toNat]
  rfl

theorem tiffWrite_count (w h comp pred : Nat) (samples : Array Nat) :
    (tiffWriteMono16 w h comp pred samples).get! (tiffIfdOff w h comp pred samples) = 9 ∧
    (tiffWriteMono16 w h comp pred samples).get! (tiffIfdOff w h comp pred samples + 1) = 0 := by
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
  generalize (le32L (8 + S.size + S.size % 2)) = L at hL ⊢
  have hA : ((#[0x49, 0x49, 42, 0] : Array UInt8) ++ L.toArray ++ S.data).size = 8 + S.size := by
    simp [hL]
  have hpad : (if (S.size % 2 == 1) = true then ([0] : List UInt8) else []).length = S.size % 2 := by
    split <;> simp_all <;> omega
  constructor
  · rw [show 8 + S.size + S.size % 2 = ((#[0x49, 0x49, 42, 0] : Array UInt8) ++
        L.toArray ++ S.data).size + (S.size % 2 + 0) by rw [hA]; omega]
    rw [get!_of_list _ _ _ (by simp only [List.length_append, hpad]; simp [le16L]; omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hpad]; omega), hpad, Nat.add_sub_cancel_left]
    rfl
  · rw [show 8 + S.size + S.size % 2 + 1 = ((#[0x49, 0x49, 42, 0] : Array UInt8) ++
        L.toArray ++ S.data).size + (S.size % 2 + 1) by rw [hA]; omega]
    rw [get!_of_list _ _ _ (by simp only [List.length_append, hpad]; simp [le16L]; omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hpad]; omega), hpad, Nat.add_sub_cancel_left]
    rfl

theorem parseIFD_tiffWrite (doc : Document) (idx : UInt32) (w h comp pred : Nat)
    (samples : Array Nat)
    (hdata : doc.data = tiffWriteMono16 w h comp pred samples)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (hw0 : 0 < w) (hh0 : 0 < h) (hwh : w * h ≤ 1 <<< 30)
    (hw : w < 4294967296) (hh : h < 4294967296) (hc : comp < 65536)
    (hn : (tiffStrip w h comp pred samples).size < 4294967296) :
    ∃ st, parseIFD doc (tiffIfdOff w h comp pred samples) idx = .ok st ∧
      st.image.width = UInt32.ofNat w ∧ st.image.height = UInt32.ofNat h ∧
      st.image.bitsPerSample = 16 ∧ st.image.compression = UInt16.ofNat comp ∧
      st.image.samplesPerPixel = 1 ∧ st.image.planarConfiguration = 1 ∧
      st.image.segments = #[oneStrip st.image 8
        (UInt64.ofNat (tiffStrip w h comp pred samples).size)] := by
  have E := parseIFDEntries_tiffWrite doc idx w h comp pred samples hdata hbig htiff hw hh hc hn
  obtain ⟨st, hrun, E⟩ := E
  have hW := E.1; have hH := E.2.1; have hB := E.2.2.1; have hC := E.2.2.2.1
  have hS := E.2.2.2.2.1; have hR := E.2.2.2.2.2.1; have hO := E.2.2.2.2.2.2.1
  have hN := E.2.2.2.2.2.2.2.1; have hhw := E.2.2.2.2.2.2.2.2.1
  have hhh := E.2.2.2.2.2.2.2.2.2.1; have htw := E.2.2.2.2.2.2.2.2.2.2.1
  have hpl := E.2.2.2.2.2.2.2.2.2.2.2.1; have hrows := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjp := E.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hex := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear E
  have hsz := tiffWrite_size w h comp pred samples
  rw [← hdata] at hsz
  have hcnt := tiffWrite_count w h comp pred samples
  rw [← hdata] at hcnt
  have hrd : ({ data := doc.data, pos := tiffIfdOff w h comp pred samples } : Reader).readU16 =
      some (9, { data := doc.data, pos := tiffIfdOff w h comp pred samples + 2 }) := by
    simp only [Reader.readU16, Reader.readBytes, show tiffIfdOff w h comp pred samples + 2 ≤ doc.data.size by omega, dif_pos]
    have h0 := extract_get! doc.data (tiffIfdOff w h comp pred samples)
      (tiffIfdOff w h comp pred samples + 2) 0 (by omega) (by omega)
    have h1 := extract_get! doc.data (tiffIfdOff w h comp pred samples)
      (tiffIfdOff w h comp pred samples + 2) 1 (by omega) (by omega)
    simp only [Nat.add_zero] at h0
    simp only [Reader.u16From, h0, h1, hcnt.1, hcnt.2]
    rfl
  have hwne : st.image.width ≠ 0 := by
    rw [hW]; intro h0; have := congrArg UInt32.toNat h0
    simp [UInt64.toNat_ofNat'] at this; omega
  have hhne : st.image.height ≠ 0 := by
    rw [hH]; intro h0; have := congrArg UInt32.toNat h0
    simp [UInt64.toNat_ofNat'] at this; omega
  have hWn : st.image.width.toNat = w := by rw [hW]; simp [UInt64.toNat_ofNat']; omega
  have hHn : st.image.height.toNat = h := by rw [hH]; simp [UInt64.toNat_ofNat']; omega
  have hsn : (tiffStrip w h comp pred samples).size + 8 + 2 + 108 + 4 ≤ doc.data.size + 8 := by
    rw [hsz]; unfold tiffIfdOff; omega
  have hseg2 : ∀ nx, buildSegments doc idx { st with nextIFD := nx, exifIfdOffset := none } =
      .ok #[oneStrip st.image 8 (UInt64.ofNat (tiffStrip w h comp pred samples).size)] :=
    fun nx => buildSegments_oneStrip doc idx { st with nextIFD := nx, exifIfdOffset := none } 8
      (UInt64.ofNat (tiffStrip w h comp pred samples).size) hhw hhh hwne hhne hS hpl
      (by rw [hWn, hHn]; exact hwh) htw hrows (by rw [hR, hH]) hO hN
      (by simp [UInt64.toNat_ofNat']; omega)
  unfold parseIFD
  simp only [hbig, htiff, Bool.false_eq_true, if_false, hrd]
  simp only [show ¬ tiffIfdOff w h comp pred samples ≥ doc.data.size by omega,
    show ¬ tiffIfdOff w h comp pred samples + 2 + 9 * 12 + 4 > doc.data.size by omega, hrun,
    if_false, bind, Except.bind, pure, Except.pure, show (9 : UInt16).toNat = 9 from rfl,
    show ¬ (9 > 4096) by decide, Nat.reduceMul]
  simp only [hex]
  rw [if_pos (by simp [hhw, hhh])]
  generalize (decU32 false (doc.data.extract (tiffIfdOff w h comp pred samples + 2 + 108)
    (tiffIfdOff w h comp pred samples + 2 + 108 + 4)) 0).toNat = nx
  rw [hseg2 nx]
  refine ⟨_, rfl, ?_, ?_, hB, ?_, hS, hpl, rfl⟩
  · show st.image.width = _; rw [hW]
    apply UInt32.toNat_inj.mp; simp [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  · show st.image.height = _; rw [hH]
    apply UInt32.toNat_inj.mp; simp [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  · show st.image.compression = _; rw [hC]
    apply UInt16.toNat_inj.mp; simp [UInt64.toNat_ofNat', UInt16.toNat_ofNat']

end Dng
