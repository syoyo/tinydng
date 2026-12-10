import Dng.Proofs.TiffScatter
import Dng.Proofs.TiffSegs
import Dng.Proofs.LjpegEncDec

/-!
# Decoding the TIFF writer's lossless-JPEG output
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem le16Bytes_size (s : Array Nat) : (le16Bytes s).size = 2 * s.size :=
  (le16Bytes_coupled s).2.1

/-- **Decode of the writer's LJPEG strip.** An image whose single full-image
strip sits at byte 8 of `tiffWriteMono16 w h 7 pred samples` decodes to the
little-endian bytes of `samples`. -/
theorem decodeImage_tiffWrite_ljpeg (doc : Document) (img : ImageInfo) (w h pred : Nat)
    (samples : Array Nat)
    (hdata : doc.data = tiffWriteMono16 w h 7 pred samples)
    (hW : img.width = UInt32.ofNat w) (hH : img.height = UInt32.ofNat h)
    (hB : img.bitsPerSample = 16) (hC : img.compression = 7)
    (hS : img.samplesPerPixel = 1) (hP : img.planarConfiguration = 1)
    (hseg : img.segments = #[oneStrip img 8 (UInt64.ofNat (tiffStrip w h 7 pred samples).size)])
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hcap : w * h * 2 ≤ decodeMemoryCap)
    (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hs : samples.size = w * h) (hval : ∀ i, i < samples.size → samples[i]! < 65536)
    (hn : (tiffStrip w h 7 pred samples).size < 2 ^ 64) :
    decodeImage doc img = .ok (le16Bytes samples) := by
  have hWn : img.width.toNat = w := by rw [hW]; simp [UInt32.toNat_ofNat']; omega
  have hHn : img.height.toNat = h := by rw [hH]; simp [UInt32.toNat_ofNat']; omega
  have hstrip : tiffStrip w h 7 pred samples = ljpegEncode w h pred samples := by
    simp [tiffStrip]
  have hdec := ljpegDecodeSingle_ljpegEncode w h pred samples hw hh hw2 hh2 hp1 hp7 hs hval
  have hext := tiffWrite_strip w h 7 pred samples
  rw [← hdata] at hext
  have hsz := tiffWrite_size w h 7 pred samples
  rw [← hdata] at hsz
  have hfit : 8 + (tiffStrip w h 7 pred samples).size ≤ doc.data.size := by
    rw [hsz]; unfold tiffIfdOff; omega
  have hlen := le16Bytes_size samples
  have hbad : bpsBad img = false := by
    simp [bpsBad, hB, hC]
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
  unfold decodeBlock segmentInput
  simp [hC, hB, show ¬ 8 > doc.data.size by omega,
    show ¬ (tiffStrip w h 7 pred samples).size > doc.data.size - 8 by omega]
  rw [Nat.mod_eq_of_lt hn, if_neg (by omega)]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hext, hstrip]
  simp only [ljpegDecodeBytes, if_pos rfl, hdec, hlen, hs, outBytesFor]
  simp only [show (16 ≤ 8) = False by decide, show (16 ≤ 16) = True by decide, if_true, if_false,
    show 2 * (w * h) = w * h * 2 by omega, if_true]
  have hsc := scatterBlock_full (le16Bytes samples)
    { offset := 8, byteCount := UInt64.ofNat (ljpegEncode w h pred samples).size, w := img.width,
      h := img.height } w h rfl rfl (by rw [hlen, hs]; omega)
  simp only [Nat.mul_one] at hsc
  simp only [beq_self_eq_true, if_true, hlen, hs, show 2 * (w * h) = w * h * 2 by omega]
  rw [hsc]

/-- **TIFF writer → reader → decoder round trip (lossless JPEG).** The file
`tiffWriteMono16 w h 7 pred samples` parses to a document with one image, and
decoding that image returns the little-endian bytes of `samples`. -/
theorem tiffWrite_ljpeg_roundtrip (w h pred : Nat) (samples : Array Nat)
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hcap : w * h * 2 ≤ decodeMemoryCap)
    (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hs : samples.size = w * h) (hval : ∀ i, i < samples.size → samples[i]! < 65536)
    (hn : (tiffStrip w h 7 pred samples).size + 16 < 4294967296) :
    ∃ doc, parseDocument (tiffWriteMono16 w h 7 pred samples) = .ok doc ∧
      doc.images.size = 1 ∧ decodeImage doc doc.images[0]! = .ok (le16Bytes samples) := by
  have hoff : tiffIfdOff w h 7 pred samples < 2 ^ 32 := by unfold tiffIfdOff; omega
  have hhdr := parseHeader_tiffWrite w h 7 pred samples hoff
  have hsz := tiffWrite_size w h 7 pred samples
  generalize hD : tiffWriteMono16 w h 7 pred samples = data at hhdr hsz
  let base : Document := { data, bigEndian := false, bigtiff := false }
  have hwh : w * h ≤ 1 <<< 30 := by simp only [decodeMemoryCap] at hcap; simp; omega
  obtain ⟨st, hpi, hW, hH, hB, hC, hS, hP, hseg, hhw, hhh, hsub, hnx, _⟩ :=
    parseIFD_tiffWrite base 0 w h 7 pred samples hD.symm rfl rfl hw hh hwh (by omega) (by omega)
      (by decide) (by omega)
  unfold parseDocument
  simp only [hhdr, bind, Except.bind, pure, Except.pure]
  have hoffne : tiffIfdOff w h 7 pred samples ≠ 0 := by unfold tiffIfdOff; omega
  simp only [bne_iff_ne, ne_eq, hoffne, not_false_eq_true, if_true]
  rw [show data.size + 2049 = (data.size + 2047) + 1 + 1 by omega]
  unfold parseDocumentLoop
  unfold parseDocumentStep
  simp [enqueue, show ¬ tiffIfdOff w h 7 pred samples ≥ data.size by omega, hoffne]
  have hpi' : parseIFD { data := data } (tiffIfdOff w h 7 pred samples) 0 = .ok st := hpi
  rw [hpi']
  simp only [stepFinish, enqueueSubIFDs, hsub, hnx, hhw, hhh]
  rw [show data.size + 2048 = (data.size + 2047) + 1 by omega]
  simp only [bind, Except.bind, hsub, hnx, hhw, hhh]
  simp [enqueue]
  simp only [pure, Except.pure]
  rw [parseDocumentLoop.eq_def]
  simp only [parseDocumentStep]
  simp [pure, Except.pure, bind, Except.bind]
  exact decodeImage_tiffWrite_ljpeg _ st.image w h pred samples hD.symm hW hH hB
    (by rw [hC]; rfl) hS hP hseg hw hh hw2 hh2 hcap hp1 hp7 hs hval (by omega)

end Dng
