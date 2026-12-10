import Dng.Proofs.LjpegHeader
import Dng.Proofs.LjpegOutput

/-!
# End-to-end: `ljpegDecodeSingle ∘ ljpegEncode = le16Bytes` (M3)
-/

set_option linter.unusedSimpArgs false

namespace Dng

def encBits (w pred : Nat) (samples : Array Nat) : List Bool :=
  ((List.range samples.size).map
    (ljpegResidual w { precision := 16, predictor := pred } samples)).flatMap encResidualBits

theorem ljpegEncode_eq (w h pred : Nat) (samples : Array Nat) (hs : samples.size = w * h) :
    ljpegEncode w h pred samples =
      ⟨(encHeader w h pred ++ stuffBytes (packBytes (encBits w pred samples)) ++
        [0xFF, 0xD9]).toArray⟩ := by
  unfold ljpegEncode encBits packStuff
  rw [hs]
  apply ByteArray.ext
  simp [ByteArray.append, ByteArray.copySlice, encHeader, List.append_assoc]

theorem ljpegPredictor_info (w : Nat) (i1 i2 : JpegInfo) (hp : i1.precision = i2.precision)
    (hq : i1.predictor = i2.predictor) : ljpegPredictor w i1 = ljpegPredictor w i2 := by
  funext s idx
  simp only [ljpegPredictor, hp, hq]

theorem ljpegStep_info (w : Nat) (i1 i2 : JpegInfo) (hp : i1.precision = i2.precision)
    (hq : i1.predictor = i2.predictor) (tbl : HCode) (ent : ByteArray) :
    ljpegStep w i1 tbl ent = ljpegStep w i2 tbl ent := by
  funext idx s
  simp only [ljpegStep, ljpegPredictor_info w i1 i2 hp hq]

/-- **LJPEG encode/decode round trip.** For any `w x h` image of 16-bit
samples (dimensions < 65536) and any Annex-H selector 1..7, the decoder
returns exactly the little-endian bytes of the samples the encoder was given. -/
theorem ljpegDecodeSingle_ljpegEncode (w h pred : Nat) (samples : Array Nat)
    (hw : 0 < w) (hh : 0 < h) (hw2 : w < 65536) (hh2 : h < 65536)
    (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hs : samples.size = w * h) (hval : ∀ i, i < samples.size → samples[i]! < 65536) :
    ljpegDecodeSingle (ljpegEncode w h pred samples) w h 1 = some (le16Bytes samples) := by
  rw [ljpegEncode_eq w h pred samples hs]
  generalize hB : encBits w pred samples = B
  generalize hd : (⟨(encHeader w h pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9]).toArray⟩
    : ByteArray) = d
  have hL := encHeader_length w h pred
  have hsz : d.size = 63 + (stuffBytes (packBytes B)).length + 2 := by
    rw [← hd]; show (encHeader w h pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9]).toArray.size = _
    simp [hL]; omega
  have hget : ∀ k, k < 63 → d[k]! = (encHeader w h pred).getD k 0 := by
    intro k hk
    rw [getElem!_pos d k (by omega)]
    subst hd
    show (encHeader w h pred ++ stuffBytes (packBytes B) ++ [0xFF, 0xD9])[k]'(by simp [hL]; omega) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_append, hL, show k < 63 by omega]
  have hparse := parseJpeg_encHeader d w h pred hw hw2 hh2 hp1 hp7 (by omega) hget
  have hent : entropyStream d 63 = some ⟨(packBytes B).toArray⟩ := by
    have := entropyStream_encoded (encHeader w h pred) (packBytes B)
    rw [hL, hd] at this
    exact this
  have h0 : d[0]!.toNat = 0xFF := by rw [hget 0 (by decide), encHeader_eq]; rfl
  have h1 : d[1]!.toNat = 0xD8 := by rw [hget 1 (by decide), encHeader_eq]; rfl
  have hscan := ljpeg_encode_decode_scan_out w { precision := 16, predictor := pred } samples hw hval
  simp only at hscan
  unfold ljpegDecodeSingle
  simp only [hparse, h0, h1, hent, encInfo, encTable_built, Nat.mul_one]
  simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh, show ¬ d.size < 2 by omega,
    encTable_built]
  erw [ljpegStep_info w (encInfo w h pred) ({ precision := 16, predictor := pred } : JpegInfo)
    rfl rfl]
  rw [← hs]
  have hB' : ((List.range samples.size).map
      (ljpegResidual w { precision := 16, predictor := pred } samples)).flatMap encResidualBits = B := hB
  rw [hB'] at hscan
  have hscan' : forIn (List.range samples.size)
      (Array.replicate samples.size 0, Array.replicate (samples.size * 2) 0, 0)
      (ljpegStep w { precision := 16, predictor := pred } encTable ⟨(packBytes B).toArray⟩) =
      some (samples, le16Bytes samples, B.length) := hscan
  rw [hscan']
  have hpl : (packBytes B).length = (B.length + 7) / 8 := by simp [packBytes]
  have hps : ({ data := (packBytes B).toArray } : ByteArray).size = (B.length + 7) / 8 := by
    show (packBytes B).toArray.size = _; simp [hpl]
  simp only [Option.bind_some, hps]
  rw [if_neg (by omega)]

end Dng
