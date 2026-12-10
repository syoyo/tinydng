import Dng.Proofs.TiffGridDoc
import Dng.Proofs.TiffRoundTripRaw
import Dng.Proofs.LjpegEncDecMulti
import Dng.Proofs.TiffScatterGen

/-!
# Grid writer: each segment decodes to its block of the image
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem le16_get (s : Array Nat) (i b : Nat) (hi : i < s.size) (hb : b < 2) :
    (le16Bytes s)[i * 2 + b]! = if b = 0 then loB s[i]! else hiB s[i]! := by
  obtain ⟨_, h2, hc⟩ := le16Bytes_coupled s
  have hsz : i * 2 + b < (le16Bytes s).size := by simp only at h2; rw [h2]; omega
  rw [getElem!_pos (le16Bytes s) _ hsz, getElem!_pos s _ hi]
  have := hc i hi
  simp only [Array.getElem?_eq_getElem hi, Option.map_some] at this
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have e := this.1
    rw [show 2 * i = i * 2 + 0 by omega, Array.getElem?_eq_getElem hsz] at e
    simpa using e
  · have e := this.2
    rw [show 2 * i + 1 = i * 2 + 1 by omega, Array.getElem?_eq_getElem hsz] at e
    simpa using e

theorem le16_same (s t : Array Nat) (i j b : Nat) (hi : i < s.size) (hj : j < t.size) (hb : b < 2)
    (he : s[i]! = t[j]!) : (le16Bytes s)[i * 2 + b]! = (le16Bytes t)[j * 2 + b]! := by
  rw [le16_get s i b hi hb, le16_get t j b hj hb, he]

theorem blockSamples_size (w h spp : Nat) (samples : Array Nat) (x0 y0 bw bh : Nat) :
    (blockSamples w h spp samples x0 y0 bw bh).size = bw * bh * spp := by
  simp [blockSamples]

theorem blockSamples_get (w h spp : Nat) (samples : Array Nat) (x0 y0 bw bh dy dx c : Nat)
    (hdy : dy < bh) (hdx : dx < bw) (hc : c < spp) (hx : x0 + dx < w) (hy : y0 + dy < h) :
    (blockSamples w h spp samples x0 y0 bw bh)[(dy * bw + dx) * spp + c]! =
      samples[((y0 + dy) * w + (x0 + dx)) * spp + c]! := by
  have hk : (dy * bw + dx) * spp + c < bw * bh * spp := by
    have : dy * bw + dx < bw * bh := by
      have : dy * bw + bw ≤ bh * bw := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdy
      rw [Nat.mul_comm bw bh]; omega
    have := Nat.mul_le_mul_right spp (show dy * bw + dx + 1 ≤ bw * bh by omega)
    rw [Nat.succ_mul] at this; omega
  have hsp : 0 < spp := by omega
  have hbw : 0 < bw := by omega
  have d1 : ((dy * bw + dx) * spp + c) / spp = dy * bw + dx := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsp, Nat.div_eq_of_lt hc]; omega
  have m1 : ((dy * bw + dx) * spp + c) % spp = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have d2 : (dy * bw + dx) / bw = dy := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbw, Nat.div_eq_of_lt hdx]; omega
  have m2 : (dy * bw + dx) % bw = dx := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdx]
  unfold blockSamples
  rw [getElem!_pos _ _ (by simp; exact hk)]
  simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range, d1, m1, d2, m2]
  rw [if_pos ⟨hx, hy⟩]

theorem blockMatches_of (w h spp : Nat) (samples : Array Nat) (seg : Segment) (x0 y0 bw bh : Nat)
    (hx : seg.x.toNat = x0) (hy : seg.y.toNat = y0) (hw : seg.w.toNat = bw) (hh : seg.h.toNat = bh)
    (hs : samples.size = w * h * spp) :
    BlockMatches (le16Bytes samples) (le16Bytes (blockSamples w h spp samples x0 y0 bw bh))
      seg spp w h := by
  refine ⟨?_, ?_⟩
  · rw [le16Bytes_size, blockSamples_size, hw, hh]; omega
  · intro dy dx c b hdy hdx hc hb hxw hyh
    rw [hx, hy, hw, hh] at *
    have hK : ((y0 + dy) * w + (x0 + dx)) * spp + c < samples.size := by
      rw [hs]
      have : (y0 + dy) * w + (x0 + dx) < w * h := by
        have : (y0 + dy) * w + w ≤ h * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hyh
        rw [Nat.mul_comm w h]; omega
      have := Nat.mul_le_mul_right spp (show (y0 + dy) * w + (x0 + dx) + 1 ≤ w * h by omega)
      rw [Nat.succ_mul] at this; omega
    have hk : (dy * bw + dx) * spp + c < (blockSamples w h spp samples x0 y0 bw bh).size := by
      rw [blockSamples_size]
      have : dy * bw + dx < bw * bh := by
        have : dy * bw + bw ≤ bh * bw := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdy
        rw [Nat.mul_comm bw bh]; omega
      have := Nat.mul_le_mul_right spp (show dy * bw + dx + 1 ≤ bw * bh by omega)
      rw [Nat.succ_mul] at this; omega
    exact le16_same _ _ _ _ b hk hK hb
      (blockSamples_get w h spp samples x0 y0 bw bh dy dx c hdy hdx hc hxw hyh)

theorem decodeBlock_grid (doc : Document) (img : ImageInfo) (seg : Segment)
    (comp spp pred bw bh : Nat) (S : Array Nat)
    (hbe : doc.bigEndian = false) (hB : img.bitsPerSample = 16)
    (hC : img.compression = UInt16.ofNat comp) (hc : comp = 1 ∨ comp = 7) (hpr : img.predictor = 1)
    (hlen : seg.byteCount.toNat = (encodeBlock comp spp pred bw bh S).length)
    (hext : doc.data.extract seg.offset.toNat (seg.offset.toNat + seg.byteCount.toNat) =
      ⟨(encodeBlock comp spp pred bw bh S).toArray⟩)
    (hfit : seg.offset.toNat + seg.byteCount.toNat ≤ doc.data.size)
    (hS : S.size = bw * bh * spp) (hval : ∀ i, i < S.size → S[i]! < 65536)
    (hbw : 0 < bw) (hbh : 0 < bh) (hbw2 : bw < 65536) (hbh2 : bh < 65536)
    (hs1 : 1 ≤ spp) (hs16 : spp ≤ 16) (hp1 : comp = 7 → 1 ≤ pred) (hp7 : comp = 7 → pred ≤ 7) :
    decodeBlock doc img seg bw bh spp = .ok (le16Bytes S) := by
  have hl16 := le16Bytes_size S
  rcases hc with rfl | rfl
  · have henc : encodeBlock 1 spp pred bw bh S = (le16Bytes S).toList := by simp [encodeBlock]
    rw [henc] at hlen hext
    simp only [Array.length_toList] at hlen
    have hneed : bw * spp * 2 * bh = seg.byteCount.toNat := by
      rw [hlen, hl16, hS]
      rw [Nat.mul_assoc bw spp 2, Nat.mul_comm spp 2, ← Nat.mul_assoc, Nat.mul_comm (bw * 2 * spp) bh]
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    have hu : unpackBlock ⟨le16Bytes S⟩ bw bh spp 16 false false = le16Bytes S := by
      rw [unpackBlock_bps16_eq_spec]
      apply Array.ext
      · simp [hl16, hS]
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      · intro i h1 h2
        simp only [Array.getElem_map, Array.getElem_range]
        rw [getElem!_pos (⟨le16Bytes S⟩ : ByteArray) i (by show i < (le16Bytes S).size; exact h2)]
        rfl
    unfold decodeBlock decodeBlockStored segmentInput
    simp only [hC, hB, hpr]
    simp [show ¬ seg.offset.toNat > doc.data.size by omega,
      show ¬ seg.byteCount.toNat > doc.data.size - seg.offset.toNat by omega, hneed,
      bind, Except.bind, pure, Except.pure, hext]
    have hsz2 : (⟨le16Bytes S⟩ : ByteArray).size = seg.byteCount.toNat := by
      show (le16Bytes S).size = _; rw [hl16, hlen, hl16]
    simp [hsz2, hbe, hu, outBytesFor, hl16, hS]
    all_goals (intro h; exact absurd (Nat.mul_comm 2 _) h)
  · have hd : ljpegDecodeBytes ⟨(encodeBlock 7 spp pred bw bh S).toArray⟩ bw bh spp =
        some (le16Bytes S) := by
      by_cases h1 : spp = 1
      · subst h1
        have := ljpegDecodeSingle_ljpegEncode bw bh pred S hbw hbh hbw2 hbh2 (hp1 rfl) (hp7 rfl)
          (by rw [hS]; omega) hval
        simp only [encodeBlock, ljpegDecodeBytes]
        simpa using this
      · have := ljpegDecodeBytes_ljpegEncodeMulti bw bh spp pred S hbw hbh hbw2 hbh2 (by omega) hs16
          (hp1 rfl) (hp7 rfl) hS hval
        simp only [encodeBlock, beq_self_eq_true, if_true, show (spp == 1) = false by simp; omega,
          Bool.false_eq_true, if_false]
        simpa using this
    unfold decodeBlock segmentInput
    simp only [hC, hB]
    simp [show ¬ seg.offset.toNat > doc.data.size by omega,
      show ¬ seg.byteCount.toNat > doc.data.size - seg.offset.toNat by omega,
      bind, Except.bind, pure, Except.pure, hext, hd, outBytesFor, hl16, hS]
    intro h; exact absurd (Nat.mul_comm 2 _) h

end Dng
