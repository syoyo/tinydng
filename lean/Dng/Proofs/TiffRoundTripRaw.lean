import Dng.Proofs.TiffRoundTrip
import Dng.Proofs.Unpack

/-!
# Decoding the TIFF writer's uncompressed output
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem decodeImage_tiffWrite_raw (doc : Document) (img : ImageInfo) (w h : Nat)
    (samples : Array Nat)
    (hdata : doc.data = tiffWriteMono16 w h 1 0 samples) (hbe : doc.bigEndian = false)
    (hW : img.width = UInt32.ofNat w) (hH : img.height = UInt32.ofNat h)
    (hB : img.bitsPerSample = 16) (hC : img.compression = 1)
    (hS : img.samplesPerPixel = 1) (hP : img.planarConfiguration = 1) (hpr : img.predictor = 1)
    (hseg : img.segments = #[oneStrip img 8 (UInt64.ofNat (tiffStrip w h 1 0 samples).size)])
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 4294967296) (hh2 : h < 4294967296)
    (hcap : w * h * 2 ≤ decodeMemoryCap)
    (hs : samples.size = w * h)
    (hn : (tiffStrip w h 1 0 samples).size < 2 ^ 64) :
    decodeImage doc img = .ok (le16Bytes samples) := by
  have hWn : img.width.toNat = w := by rw [hW]; simp [UInt32.toNat_ofNat']; omega
  have hHn : img.height.toNat = h := by rw [hH]; simp [UInt32.toNat_ofNat']; omega
  have hlen := le16Bytes_size samples
  have hstrip : tiffStrip w h 1 0 samples = ⟨le16Bytes samples⟩ := by simp [tiffStrip]
  have hssz : (tiffStrip w h 1 0 samples).size = w * h * 2 := by
    rw [hstrip]; show (le16Bytes samples).size = _; rw [hlen, hs]; omega
  have hext := tiffWrite_strip w h 1 0 samples
  rw [← hdata] at hext
  have hsz := tiffWrite_size w h 1 0 samples
  rw [← hdata] at hsz
  have hfit : 8 + (tiffStrip w h 1 0 samples).size ≤ doc.data.size := by
    rw [hsz]; unfold tiffIfdOff; omega
  have hbad : bpsBad img = false := by simp [bpsBad, hB, hC]
  have hbig : imageTooBig img = false := by
    simp only [imageTooBig, hWn, hHn, hS, hB]
    simp only [decodeMemoryCap] at hcap
    simp [outBytesFor, decodeMemoryCap]
    omega
  unfold decodeImage
  simp only [hWn, hHn, hS, hB, hC, hP, hseg, hbad, hbig]
  simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh, outBytesFor, foldlMError]
  unfold decodeSegment
  simp only [oneStrip, hWn, hHn, hS, hB, hP]
  simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh]
  unfold decodeBlock decodeBlockStored segmentInput
  simp [hC, hB, hpr, hssz, show ¬ 8 > doc.data.size by omega]
  have hmod : w * h * 2 % 18446744073709551616 = w * h * 2 := Nat.mod_eq_of_lt (by omega)
  have e2 : w * 2 * h = w * h * 2 := Nat.mul_right_comm w 2 h
  simp only [e2]
  rw [hmod, if_neg (by omega), if_neg (by omega)]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show 8 + w * h * 2 = 8 + (tiffStrip w h 1 0 samples).size by rw [hssz], hext, hstrip]
  have hu : unpackBlock ⟨le16Bytes samples⟩ w h 1 16 false false = le16Bytes samples := by
    rw [unpackBlock_bps16_eq_spec]
    apply Array.ext
    · simp [hlen, hs]; omega
    · intro i h1 h2
      simp only [Array.getElem_map, Array.getElem_range]
      rw [getElem!_pos (⟨le16Bytes samples⟩ : ByteArray) i (by show i < (le16Bytes samples).size; exact h2)]
      rfl
  have hsz2 : (⟨le16Bytes samples⟩ : ByteArray).size = w * 2 * h := by
    show (le16Bytes samples).size = _; rw [hlen, hs]; omega
  rw [← e2]
  simp only [hsz2, if_true, hbe, hu, outBytesFor, hlen, hs]
  simp only [show (16 ≤ 8) = False by decide, show (16 ≤ 16) = True by decide, if_true, if_false,
    show 2 * (w * h) = w * h * 2 by omega, if_true]
  have hsc := scatterBlock_full (le16Bytes samples)
    { offset := 8, byteCount := UInt64.ofNat w * UInt64.ofNat h * 2, w := img.width,
      h := img.height } w h rfl rfl (by rw [hlen, hs]; omega)
  simp only [Nat.mul_one] at hsc
  rw [e2, hsc]

/-- **TIFF writer → reader → decoder round trip (uncompressed).** -/
theorem tiffWrite_raw_roundtrip (w h : Nat) (samples : Array Nat)
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hcap : w * h * 2 ≤ decodeMemoryCap)
    (hs : samples.size = w * h)
    (hn : (tiffStrip w h 1 0 samples).size + 16 < 4294967296) :
    ∃ doc, parseDocument (tiffWriteMono16 w h 1 0 samples) = .ok doc ∧
      doc.images.size = 1 ∧ decodeImage doc doc.images[0]! = .ok (le16Bytes samples) := by
  have hoff : tiffIfdOff w h 1 0 samples < 2 ^ 32 := by unfold tiffIfdOff; omega
  have hhdr := parseHeader_tiffWrite w h 1 0 samples hoff
  have hsz := tiffWrite_size w h 1 0 samples
  generalize hD : tiffWriteMono16 w h 1 0 samples = data at hhdr hsz
  let base : Document := { data, bigEndian := false, bigtiff := false }
  have hwh : w * h ≤ 1 <<< 30 := by simp only [decodeMemoryCap] at hcap; simp; omega
  obtain ⟨st, hpi, hW, hH, hB, hC, hS, hP, hseg, hhw, hhh, hsub, hnx, hpr⟩ :=
    parseIFD_tiffWrite base 0 w h 1 0 samples hD.symm rfl rfl hw hh hwh (by omega) (by omega)
      (by decide) (by omega)
  unfold parseDocument
  simp only [hhdr, bind, Except.bind, pure, Except.pure]
  have hoffne : tiffIfdOff w h 1 0 samples ≠ 0 := by unfold tiffIfdOff; omega
  simp only [bne_iff_ne, ne_eq, hoffne, not_false_eq_true, if_true]
  rw [show data.size + 2049 = (data.size + 2047) + 1 + 1 by omega]
  unfold parseDocumentLoop
  unfold parseDocumentStep
  simp [enqueue, show ¬ tiffIfdOff w h 1 0 samples ≥ data.size by omega, hoffne]
  have hpi' : parseIFD { data := data } (tiffIfdOff w h 1 0 samples) 0 = .ok st := hpi
  rw [hpi']
  simp only [stepFinish, enqueueSubIFDs, hsub, hnx, hhw, hhh]
  rw [show data.size + 2048 = (data.size + 2047) + 1 by omega]
  simp only [bind, Except.bind, hsub, hnx, hhw, hhh]
  simp [enqueue]
  simp only [pure, Except.pure]
  rw [parseDocumentLoop.eq_def]
  simp only [parseDocumentStep]
  simp [pure, Except.pure, bind, Except.bind]
  exact decodeImage_tiffWrite_raw _ st.image w h samples hD.symm rfl hW hH hB
    (by rw [hC]; rfl) hS hP hpr hseg hw hh (by omega) (by omega) hcap hs (by omega)

end Dng
