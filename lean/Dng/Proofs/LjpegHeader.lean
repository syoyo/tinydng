import Dng.Encode.Ljpeg
set_option linter.unusedSimpArgs false

/-!
# The encoder's header parses back (M3)
-/

namespace Dng

/-- The 63 header bytes `ljpegEncode` writes (SOI, SOF3, DHT, SOS). -/
def encHeader (w h pred : Nat) : List UInt8 :=
  [(0xFF : UInt8), 0xD8] ++
  ([(0xFF : UInt8), 0xC3] ++ be16 11 ++ [(16 : UInt8)] ++ be16 h ++ be16 w ++ [(1 : UInt8), 1, 0x11, 0]) ++
  ([(0xFF : UInt8), 0xC4] ++ be16 (2 + 1 + 16 + 17) ++ [(0x00 : UInt8)] ++
    ((List.range 16).map (fun i => UInt8.ofNat (encCounts[i + 1]!))) ++
    (encSyms.toList.map UInt8.ofNat)) ++
  ([(0xFF : UInt8), 0xDA] ++ be16 8 ++ [(1 : UInt8), 1, 0x00, UInt8.ofNat pred, 0, 0])

theorem encHeader_length (w h pred : Nat) : (encHeader w h pred).length = 63 := by
  simp [encHeader, be16, encSyms]

theorem be16_hi (v : Nat) (hv : v < 65536) : (UInt8.ofNat (v / 256 % 256)).toNat * 256 +
    (UInt8.ofNat (v % 256)).toNat = v := by
  simp only [UInt8.toNat_ofNat']
  omega

theorem encTable_built : buildLjpegH encSyms encCounts = some encTable := by
  have : (buildLjpegH encSyms encCounts).map (·.tab) = some encTable.tab := by decide +kernel
  revert this
  cases buildLjpegH encSyms encCounts with
  | none => simp
  | some t => intro h; simp at h; cases t; simp_all [encTable]

/-- The JPEG description the decoder reads from `encHeader`. -/
def encInfo (w h pred : Nat) : JpegInfo :=
  { precision := 16, width := w, height := h, compIds := #[1],
    sosComps := #[(1, 0, 0)], tables := #[encSyms], tableCounts := #[encCounts],
    predictor := pred, pt := 0, entropyStart := 63 }

theorem encHeader_eq (w h pred : Nat) : encHeader w h pred =
    [0xFF, 0xD8,
     0xFF, 0xC3, 0, 11, 16, UInt8.ofNat (h / 256 % 256), UInt8.ofNat (h % 256),
       UInt8.ofNat (w / 256 % 256), UInt8.ofNat (w % 256), 1, 1, 0x11, 0,
     0xFF, 0xC4, 0, 36, 0,
       0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
     0xFF, 0xDA, 0, 8, 1, 1, 0, UInt8.ofNat pred, 0, 0] := by
  rfl

theorem parseJpeg_encHeader (d : ByteArray) (w h pred : Nat)
    (hw : 0 < w) (hw2 : w < 65536) (hh : h < 65536) (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hsz : 65 ≤ d.size)
    (hd : ∀ k, k < 63 → d[k]! = (encHeader w h pred).getD k 0) :
    parseJpeg d 2 1000 {} = some (encInfo w h pred) := by
  have R : ∀ k, k < 63 → d[k]!.toNat = ((encHeader w h pred).getD k 0).toNat := by
    intro k hk; rw [hd k hk]
  rw [encHeader_eq] at R
  have r2 : d[2]!.toNat = 255 := by rw [R 2 (by decide)]; rfl
  have r3 : d[3]!.toNat = 195 := by rw [R 3 (by decide)]; rfl
  have r4 : d[4]!.toNat = 0 := by rw [R 4 (by decide)]; rfl
  have r5 : d[5]!.toNat = 11 := by rw [R 5 (by decide)]; rfl
  have r6 : d[6]!.toNat = 16 := by rw [R 6 (by decide)]; rfl
  have r7 : d[7]!.toNat = (UInt8.ofNat (h / 256 % 256)).toNat := by rw [R 7 (by decide)]; rfl
  have r8 : d[8]!.toNat = (UInt8.ofNat (h % 256)).toNat := by rw [R 8 (by decide)]; rfl
  have r9 : d[9]!.toNat = (UInt8.ofNat (w / 256 % 256)).toNat := by rw [R 9 (by decide)]; rfl
  have r10 : d[10]!.toNat = (UInt8.ofNat (w % 256)).toNat := by rw [R 10 (by decide)]; rfl
  have r11 : d[11]!.toNat = 1 := by rw [R 11 (by decide)]; rfl
  have r12 : d[12]!.toNat = 1 := by rw [R 12 (by decide)]; rfl
  have r13 : d[13]!.toNat = 17 := by rw [R 13 (by decide)]; rfl
  have r14 : d[14]!.toNat = 0 := by rw [R 14 (by decide)]; rfl
  have r15 : d[15]!.toNat = 255 := by rw [R 15 (by decide)]; rfl
  have r16 : d[16]!.toNat = 196 := by rw [R 16 (by decide)]; rfl
  have r17 : d[17]!.toNat = 0 := by rw [R 17 (by decide)]; rfl
  have r18 : d[18]!.toNat = 36 := by rw [R 18 (by decide)]; rfl
  have r19 : d[19]!.toNat = 0 := by rw [R 19 (by decide)]; rfl
  have r20 : d[20]!.toNat = 0 := by rw [R 20 (by decide)]; rfl
  have r21 : d[21]!.toNat = 0 := by rw [R 21 (by decide)]; rfl
  have r22 : d[22]!.toNat = 0 := by rw [R 22 (by decide)]; rfl
  have r23 : d[23]!.toNat = 0 := by rw [R 23 (by decide)]; rfl
  have r24 : d[24]!.toNat = 17 := by rw [R 24 (by decide)]; rfl
  have r25 : d[25]!.toNat = 0 := by rw [R 25 (by decide)]; rfl
  have r26 : d[26]!.toNat = 0 := by rw [R 26 (by decide)]; rfl
  have r27 : d[27]!.toNat = 0 := by rw [R 27 (by decide)]; rfl
  have r28 : d[28]!.toNat = 0 := by rw [R 28 (by decide)]; rfl
  have r29 : d[29]!.toNat = 0 := by rw [R 29 (by decide)]; rfl
  have r30 : d[30]!.toNat = 0 := by rw [R 30 (by decide)]; rfl
  have r31 : d[31]!.toNat = 0 := by rw [R 31 (by decide)]; rfl
  have r32 : d[32]!.toNat = 0 := by rw [R 32 (by decide)]; rfl
  have r33 : d[33]!.toNat = 0 := by rw [R 33 (by decide)]; rfl
  have r34 : d[34]!.toNat = 0 := by rw [R 34 (by decide)]; rfl
  have r35 : d[35]!.toNat = 0 := by rw [R 35 (by decide)]; rfl
  have r36 : d[36]!.toNat = 0 := by rw [R 36 (by decide)]; rfl
  have r37 : d[37]!.toNat = 1 := by rw [R 37 (by decide)]; rfl
  have r38 : d[38]!.toNat = 2 := by rw [R 38 (by decide)]; rfl
  have r39 : d[39]!.toNat = 3 := by rw [R 39 (by decide)]; rfl
  have r40 : d[40]!.toNat = 4 := by rw [R 40 (by decide)]; rfl
  have r41 : d[41]!.toNat = 5 := by rw [R 41 (by decide)]; rfl
  have r42 : d[42]!.toNat = 6 := by rw [R 42 (by decide)]; rfl
  have r43 : d[43]!.toNat = 7 := by rw [R 43 (by decide)]; rfl
  have r44 : d[44]!.toNat = 8 := by rw [R 44 (by decide)]; rfl
  have r45 : d[45]!.toNat = 9 := by rw [R 45 (by decide)]; rfl
  have r46 : d[46]!.toNat = 10 := by rw [R 46 (by decide)]; rfl
  have r47 : d[47]!.toNat = 11 := by rw [R 47 (by decide)]; rfl
  have r48 : d[48]!.toNat = 12 := by rw [R 48 (by decide)]; rfl
  have r49 : d[49]!.toNat = 13 := by rw [R 49 (by decide)]; rfl
  have r50 : d[50]!.toNat = 14 := by rw [R 50 (by decide)]; rfl
  have r51 : d[51]!.toNat = 15 := by rw [R 51 (by decide)]; rfl
  have r52 : d[52]!.toNat = 16 := by rw [R 52 (by decide)]; rfl
  have r53 : d[53]!.toNat = 255 := by rw [R 53 (by decide)]; rfl
  have r54 : d[54]!.toNat = 218 := by rw [R 54 (by decide)]; rfl
  have r55 : d[55]!.toNat = 0 := by rw [R 55 (by decide)]; rfl
  have r56 : d[56]!.toNat = 8 := by rw [R 56 (by decide)]; rfl
  have r57 : d[57]!.toNat = 1 := by rw [R 57 (by decide)]; rfl
  have r58 : d[58]!.toNat = 1 := by rw [R 58 (by decide)]; rfl
  have r59 : d[59]!.toNat = 0 := by rw [R 59 (by decide)]; rfl
  have r60 : d[60]!.toNat = (UInt8.ofNat pred).toNat := by rw [R 60 (by decide)]; rfl
  have r61 : d[61]!.toNat = 0 := by rw [R 61 (by decide)]; rfl
  have r62 : d[62]!.toNat = 0 := by rw [R 62 (by decide)]; rfl
  have hH : (UInt8.ofNat (h / 256 % 256)).toNat * 256 + (UInt8.ofNat (h % 256)).toNat = h :=
    be16_hi h hh
  have hW : (UInt8.ofNat (w / 256 % 256)).toNat * 256 + (UInt8.ofNat (w % 256)).toNat = w :=
    be16_hi w hw2
  have hP : (UInt8.ofNat pred).toNat = pred := by simp only [UInt8.toNat_ofNat']; omega
  clear R hd
  rw [parseJpeg]
  simp only [jbig16, Nat.reduceAdd, Nat.reduceMul, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
    r12, r13, r14, hH, hW]
  simp [show ¬ (3 ≥ d.size) by omega, show ¬ (13 ≥ d.size) by omega, Nat.pos_iff_ne_zero.mp hw]
  refine ⟨by omega, by omega, ⟨r13, r14⟩, ?_⟩
  rw [r12, parseJpeg]
  simp only [jbig16, Nat.reduceAdd, Nat.reduceMul, r15, r16, r17, r18]
  simp [show ¬ (16 ≥ d.size) by omega, show ¬ (18 ≥ d.size) by omega]
  have L17 : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := rfl
  have hC : (List.range 17).toArray.map
      (fun i => if (i == 0) = true then 0 else d[19 + i]!.toNat) = encCounts := by
    rw [L17]
    simp only [List.map_toArray, List.map_cons, List.map_nil, Nat.reduceAdd, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52]
    rfl
  have hS : (List.range 17).toArray.map (fun i => d[36 + i]!.toNat) = encSyms := by
    rw [L17]
    simp only [List.map_toArray, List.map_cons, List.map_nil, Nat.reduceAdd, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52]
    rfl
  have hN : Array.foldl (fun a c => a + c) 0 encCounts = 17 := by decide
  rw [parseDht]
  simp only [Nat.reduceAdd, r19, hC, hN, hS, encTable_built]
  simp
  refine ⟨by omega, ?_⟩
  rw [parseDht]
  simp only [beq_self_eq_true, if_true]
  rw [parseJpeg]
  simp only [jbig16, Nat.reduceAdd, Nat.reduceMul, r53, r54, r55, r56, r57, r58, r59, r60, r61,
    r62, hP]
  simp [show ¬ (54 ≥ d.size) by omega, show ¬ (56 ≥ d.size) by omega, encInfo]
  simp only [r58, r59]
  refine ⟨by omega, by decide, ⟨by omega, hp7⟩, by decide⟩

end Dng
