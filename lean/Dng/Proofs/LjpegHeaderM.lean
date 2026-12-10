import Dng.Proofs.LjpegHeader

/-!
# The multi-component encoder's header parses back

Segment-level lemmas for `parseJpeg` on SOF3 / DHT / SOS segments laid out
like `encHeaderM`, at an arbitrary position, then the whole header.
-/

set_option linter.unusedSimpArgs false

namespace Dng

def sofComps (n : Nat) : Array Nat := (List.range n).toArray.map (fun c => c + 1)
def sosCompsM (n : Nat) : Array (Nat × Nat × Nat) :=
  (List.range n).toArray.map (fun c => (c + 1, 0, 0))

theorem parseJpeg_sof (d : ByteArray) (pos fuel : Nat) (st : JpegInfo) (n w h : Nat)
    (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hw0 : 0 < w)
    (hsz : pos + 2 + (8 + 3 * n) ≤ d.size)
    (h0 : d[pos]!.toNat = 0xFF) (h1 : d[pos + 1]!.toNat = 0xC3)
    (hlen : jbig16 d (pos + 2) = 8 + 3 * n) (hp : d[pos + 4]!.toNat = 16)
    (hh : jbig16 d (pos + 5) = h) (hw : jbig16 d (pos + 7) = w)
    (hn : d[pos + 9]!.toNat = n)
    (hc : ∀ c, c < n → d[pos + 10 + c * 3]!.toNat = c + 1 ∧
      d[pos + 10 + c * 3 + 1]!.toNat = 0x11 ∧ d[pos + 10 + c * 3 + 2]!.toNat = 0) :
    parseJpeg d pos (fuel + 1) st =
      parseJpeg d (pos + 2 + (8 + 3 * n)) fuel
        { st with precision := 16, width := w, height := h, compIds := sofComps n } := by
  have hcomps : (List.range n).toArray.map (fun c =>
      (d[pos + 10 + c * 3]!.toNat, d[pos + 10 + c * 3 + 1]!.toNat,
        d[pos + 10 + c * 3 + 2]!.toNat)) =
      (List.range n).toArray.map (fun c => (c + 1, 0x11, 0)) := by
    simp only [List.map_toArray]
    congr 1
    apply List.map_congr_left
    intro c hc'
    have := hc c (List.mem_range.mp hc')
    rw [this.1, this.2.1, this.2.2]
  rw [parseJpeg]
  simp only [h0, h1, hlen, hp, hh, hw, hn, hcomps]
  have hne : ¬ (pos + 1 ≥ d.size) := by omega
  have hne3 : ¬ (pos + 3 ≥ d.size) := by omega
  simp [hne, hne3, show ¬ (8 + 3 * n < 11) by omega, show ¬ n < 1 by omega,
    show ¬ 16 < n by omega, Nat.pos_iff_ne_zero.mp hw0, hsz]
  have hall : (Array.range n).all (fun _ => true) 0 n = true := by
    have := (Array.all_eq_true (as := Array.range n) (p := fun _ => true)).mpr (fun _ _ => rfl)
    simpa using this
  have huniq : ¬ (∃ x, x < n ∧ ∃ x_1, x_1 < x ∧
      (Array.map (fun c => (c + 1, 17, 0)) (Array.range n))[x]!.fst =
      (Array.map (fun c => (c + 1, 17, 0)) (Array.range n))[x_1]!.fst) := by
    rintro ⟨x, hx, y, hy, he⟩
    rw [getElem!_pos _ x (by simp; omega), getElem!_pos _ y (by simp; omega)] at he
    simp at he; omega
  have hcid : Array.map ((fun (c : Nat × Nat × Nat) => c.fst) ∘ fun c => (c + 1, 17, 0))
      (Array.range n) = sofComps n := by
    simp [sofComps, Function.comp_def, Array.range]
  rw [if_neg (by omega), if_neg (by simp only [hall, huniq]; simp), hcid]

theorem encDht_payload_cnt : ∀ i, i < 16 →
    (((encDht.drop 4).getD (i + 1) 0).toNat) = encCounts[i + 1]! := by decide

theorem encDht_payload_sym : ∀ i, i < 17 →
    (((encDht.drop 4).getD (17 + i) 0).toNat) = i := by decide

theorem parseJpeg_dht (d : ByteArray) (pos fuel : Nat) (st : JpegInfo)
    (htab : st.tables = #[]) (hcnt : st.tableCounts = #[]) (hsz : pos + 38 ≤ d.size)
    (h0 : d[pos]!.toNat = 0xFF) (h1 : d[pos + 1]!.toNat = 0xC4)
    (hlen : jbig16 d (pos + 2) = 36)
    (hb : ∀ k, k < 34 → d[pos + 4 + k]!.toNat = ((encDht.drop 4).getD k 0).toNat) :
    parseJpeg d pos (fuel + 1) st =
      parseJpeg d (pos + 2 + 36) fuel { st with tables := #[encSyms], tableCounts := #[encCounts] } := by
  have hq : d[pos + 4]!.toNat = 0 := by
    have := hb 0 (by decide); rw [Nat.add_zero] at this; exact this.trans (by decide)
  have hC : (List.range 17).toArray.map
      (fun i => if (i == 0) = true then 0 else d[pos + 4 + i]!.toNat) = encCounts := by
    apply Array.ext
    · simp [encCounts]
    · intro i h1 h2
      simp only [List.map_toArray, List.size_toArray, List.length_map, List.length_range] at h1
      simp only [List.map_toArray, List.getElem_toArray, List.getElem_map, List.getElem_range]
      by_cases hi : i = 0
      · subst hi; rfl
      · simp only [show (i == 0) = false by simp [hi], Bool.false_eq_true, if_false]
        have := hb i (by omega)
        rw [this]
        have := encDht_payload_cnt (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        rw [this, getElem!_pos encCounts i h2]
  have hS : (List.range 17).toArray.map (fun i => d[pos + 4 + 17 + i]!.toNat) = encSyms := by
    apply Array.ext
    · simp [encSyms]
    · intro i h1 h2
      simp only [List.map_toArray, List.size_toArray, List.length_map, List.length_range] at h1
      simp only [List.map_toArray, List.getElem_toArray, List.getElem_map, List.getElem_range]
      rw [show pos + 4 + 17 + i = pos + 4 + (17 + i) by omega, hb (17 + i) (by omega),
        encDht_payload_sym i h1]
      simp [encSyms]
  have hN : Array.foldl (fun a c => a + c) 0 encCounts = 17 := by decide
  rw [parseJpeg]
  simp only [h0, h1, hlen]
  simp [show ¬ (pos + 1 ≥ d.size) by omega, show ¬ (pos + 3 ≥ d.size) by omega,
    show ¬ (d.size < pos + 2 + 36) by omega]
  rw [parseDht]
  simp only [hq, hC, hN, hS, encTable_built]
  simp [show ¬ (pos + 4 + 17 > pos + 2 + 36) by omega, show ¬ (pos + 4 + 17 + 17 > pos + 2 + 36) by omega,
    htab, hcnt]
  rw [parseDht]
  simp [show pos + 4 + 17 + 17 = pos + 2 + 36 by omega]

theorem parseJpeg_sos (d : ByteArray) (pos fuel : Nat) (st : JpegInfo) (n pred : Nat)
    (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7)
    (hids : st.compIds = sofComps n) (htab : st.tables.size = 1) (hprec : st.precision = 16)
    (hsz : pos + 2 + (6 + 2 * n) ≤ d.size)
    (h0 : d[pos]!.toNat = 0xFF) (h1 : d[pos + 1]!.toNat = 0xDA)
    (hlen : jbig16 d (pos + 2) = 6 + 2 * n) (hn : d[pos + 4]!.toNat = n)
    (hc : ∀ i, i < n → d[pos + 5 + i * 2]!.toNat = i + 1 ∧ d[pos + 6 + i * 2]!.toNat = 0)
    (hs : d[pos + 4 + 1 + n * 2]!.toNat = pred) (he : d[pos + 4 + 1 + n * 2 + 1]!.toNat = 0)
    (ha : d[pos + 4 + 1 + n * 2 + 2]!.toNat = 0) :
    parseJpeg d pos (fuel + 1) st =
      some { st with sosComps := sosCompsM n, predictor := pred, pt := 0,
                     entropyStart := pos + 2 + (6 + 2 * n) } := by
  have hcomps : (List.range n).toArray.map (fun i =>
      (d[pos + 5 + i * 2]!.toNat, d[pos + 6 + i * 2]!.toNat >>> 4,
        d[pos + 6 + i * 2]!.toNat &&& 15)) = sosCompsM n := by
    simp only [List.map_toArray, sosCompsM]
    congr 1
    apply List.map_congr_left
    intro c hc'
    have := hc c (List.mem_range.mp hc')
    rw [this.1, this.2]
    rfl
  have hsize : (sofComps n).size = n := by simp [sofComps]
  rw [parseJpeg]
  simp only [h0, h1, hlen, hn, hcomps, hs, he, ha, hids, hsize, htab, hprec]
  simp [show ¬ (pos + 1 ≥ d.size) by omega, show ¬ (pos + 3 ≥ d.size) by omega,
    show ¬ (d.size < pos + 2 + (6 + 2 * n)) by omega, show ¬ n < 1 by omega,
    show ¬ 16 < n by omega, show ¬ pred < 1 by omega, show ¬ 7 < pred by omega]
  refine ⟨by omega, fun x hx => ?_⟩
  have g1 : (sosCompsM n)[x]! = (x + 1, 0, 0) := by
    rw [getElem!_pos _ x (by simp [sosCompsM]; omega)]; simp [sosCompsM]
  have g2 : (sofComps n)[x]! = x + 1 := by
    rw [getElem!_pos _ x (by simp [sofComps]; omega)]; simp [sofComps]
  simp [g1, g2]

/-! ## Byte layout of `encHeaderM` -/

def hdrL0 (w h n : Nat) : List UInt8 :=
  [(0xFF : UInt8), 0xD8, 0xFF, 0xC3] ++ be16 (8 + 3 * n) ++ [(16 : UInt8)] ++ be16 h ++ be16 w ++
    [UInt8.ofNat n]
def hdrF3 (n : Nat) : List UInt8 := (List.range n).flatMap (fun c => [UInt8.ofNat (c + 1), 0x11, 0])
def hdrM (n : Nat) : List UInt8 := encDht ++ [(0xFF : UInt8), 0xDA] ++ be16 (6 + 2 * n) ++ [UInt8.ofNat n]
def hdrF2 (n : Nat) : List UInt8 := (List.range n).flatMap (fun c => [UInt8.ofNat (c + 1), 0])
def hdrT (pred : Nat) : List UInt8 := [UInt8.ofNat pred, 0, 0]

theorem encHeaderM_split (w h n pred : Nat) :
    encHeaderM w h n pred = hdrL0 w h n ++ hdrF3 n ++ hdrM n ++ hdrF2 n ++ hdrT pred := by
  simp [encHeaderM, hdrL0, hdrF3, hdrM, hdrF2, hdrT, List.append_assoc]

theorem encDht_length : encDht.length = 38 := by decide

theorem flatMap_range_length (K : Nat) (f : Nat → List UInt8) (hf : ∀ a, (f a).length = K) :
    ∀ n, ((List.range n).flatMap f).length = K * n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append]; simp [ih, hf, Nat.mul_succ]

theorem hdrF3_length (n : Nat) : (hdrF3 n).length = 3 * n :=
  flatMap_range_length 3 _ (fun _ => rfl) n
theorem hdrF2_length (n : Nat) : (hdrF2 n).length = 2 * n :=
  flatMap_range_length 2 _ (fun _ => rfl) n
theorem hdrL0_length (w h n : Nat) : (hdrL0 w h n).length = 12 := by simp [hdrL0, be16]
theorem hdrM_length (n : Nat) : (hdrM n).length = 43 := by simp [hdrM, be16, encDht_length]

theorem encHeaderM_length (w h n pred : Nat) : (encHeaderM w h n pred).length = 58 + 5 * n := by
  rw [encHeaderM_split]
  simp only [List.length_append, hdrL0_length, hdrF3_length, hdrM_length, hdrF2_length]
  simp [hdrT]; omega

theorem getD_app_l (A B : List UInt8) (k : Nat) (hk : k < A.length) :
    (A ++ B).getD k 0 = A.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left hk]

theorem getD_app_r (A B : List UInt8) (k : Nat) (hk : A.length ≤ k) :
    (A ++ B).getD k 0 = B.getD (k - A.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right hk]

theorem getD_flatMapK {α : Type} (K : Nat) (f : α → List UInt8) (hf : ∀ a, (f a).length = K) :
    ∀ (E : List α) (i k : Nat) (hi : i < E.length), k < K →
      (E.flatMap f).getD (K * i + k) 0 = (f E[i]).getD k 0 := by
  intro E
  induction E with
  | nil => intro i k hi; simp at hi
  | cons a E ih =>
    intro i k hi hk
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact getD_app_l _ _ _ (by rw [hf]; exact hk)
    | succ i =>
      simp only [List.getElem_cons_succ]
      simp only [List.length_cons] at hi
      rw [← ih i k (by omega) hk, getD_app_r _ _ _ (by rw [hf]; rw [Nat.mul_succ]; omega), hf]
      congr 1
      rw [Nat.mul_succ]; omega

section
variable (w h n pred : Nat)

theorem hdr_L0 (k : Nat) (hk : k < 12) :
    (encHeaderM w h n pred).getD k 0 = (hdrL0 w h n).getD k 0 := by
  rw [encHeaderM_split]
  simp only [List.append_assoc]
  exact getD_app_l _ _ _ (by rw [hdrL0_length]; exact hk)

theorem hdr_F3 (c j : Nat) (hc : c < n) (hj : j < 3) :
    (encHeaderM w h n pred).getD (12 + (3 * c + j)) 0 = [UInt8.ofNat (c + 1), 0x11, 0].getD j 0 := by
  rw [encHeaderM_split]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (by rw [hdrL0_length]; omega), hdrL0_length,
    show 12 + (3 * c + j) - 12 = 3 * c + j by omega,
    getD_app_l _ _ _ (by rw [hdrF3_length]; omega)]
  unfold hdrF3
  rw [getD_flatMapK 3 _ (fun _ => rfl) _ c j (by simp; exact hc) hj]
  simp

theorem hdr_M (k : Nat) (hk : k < 43) :
    (encHeaderM w h n pred).getD (12 + 3 * n + k) 0 = (hdrM n).getD k 0 := by
  rw [encHeaderM_split]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (by rw [hdrL0_length]; omega), hdrL0_length,
    getD_app_r _ _ _ (by rw [hdrF3_length]; omega), hdrF3_length,
    getD_app_l _ _ _ (by rw [hdrM_length]; omega)]
  congr 1; omega

theorem hdr_F2 (c j : Nat) (hc : c < n) (hj : j < 2) :
    (encHeaderM w h n pred).getD (55 + 3 * n + (2 * c + j)) 0 = [UInt8.ofNat (c + 1), 0].getD j 0 := by
  rw [encHeaderM_split]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (by rw [hdrL0_length]; omega), hdrL0_length,
    getD_app_r _ _ _ (by rw [hdrF3_length]; omega), hdrF3_length,
    getD_app_r _ _ _ (by rw [hdrM_length]; omega), hdrM_length,
    show 55 + 3 * n + (2 * c + j) - 12 - 3 * n - 43 = 2 * c + j by omega,
    getD_app_l _ _ _ (by rw [hdrF2_length]; omega)]
  unfold hdrF2
  rw [getD_flatMapK 2 _ (fun _ => rfl) _ c j (by simp; exact hc) hj]
  simp

theorem hdr_T (k : Nat) (hk : k < 3) :
    (encHeaderM w h n pred).getD (55 + 5 * n + k) 0 = (hdrT pred).getD k 0 := by
  rw [encHeaderM_split]
  simp only [List.append_assoc]
  rw [getD_app_r _ _ _ (by rw [hdrL0_length]; omega), hdrL0_length,
    getD_app_r _ _ _ (by rw [hdrF3_length]; omega), hdrF3_length,
    getD_app_r _ _ _ (by rw [hdrM_length]; omega), hdrM_length,
    getD_app_r _ _ _ (by rw [hdrF2_length]; omega), hdrF2_length]
  congr 1; omega

end

def encInfoM (w h n pred : Nat) : JpegInfo :=
  { precision := 16, width := w, height := h, compIds := sofComps n, sosComps := sosCompsM n,
    tables := #[encSyms], tableCounts := #[encCounts], predictor := pred, pt := 0,
    entropyStart := 58 + 5 * n }

theorem u8_small (v : Nat) (hv : v < 256) : (UInt8.ofNat v).toNat = v := by
  simp only [UInt8.toNat_ofNat']; omega

theorem parseJpeg_encHeaderM (d : ByteArray) (w h n pred : Nat)
    (hw : 0 < w) (hw2 : w < 65536) (hh : h < 65536) (hn1 : 1 ≤ n) (hn16 : n ≤ 16)
    (hp1 : 1 ≤ pred) (hp7 : pred ≤ 7) (hsz : 58 + 5 * n ≤ d.size)
    (hd : ∀ k, k < 58 + 5 * n → d[k]! = (encHeaderM w h n pred).getD k 0) :
    parseJpeg d 2 1000 {} = some (encInfoM w h n pred) := by
  have L0 : ∀ k, k < 12 → d[k]!.toNat = ((hdrL0 w h n).getD k 0).toNat := by
    intro k hk; rw [hd k (by omega), hdr_L0 w h n pred k hk]
  have F3 : ∀ c j, c < n → j < 3 →
      d[12 + (3 * c + j)]!.toNat = ([UInt8.ofNat (c + 1), 0x11, 0].getD j 0).toNat := by
    intro c j hc hj; rw [hd _ (by omega), hdr_F3 w h n pred c j hc hj]
  have M : ∀ k, k < 43 → d[12 + 3 * n + k]!.toNat = ((hdrM n).getD k 0).toNat := by
    intro k hk; rw [hd _ (by omega), hdr_M w h n pred k hk]
  have F2 : ∀ c j, c < n → j < 2 →
      d[55 + 3 * n + (2 * c + j)]!.toNat = ([UInt8.ofNat (c + 1), 0].getD j 0).toNat := by
    intro c j hc hj; rw [hd _ (by omega), hdr_F2 w h n pred c j hc hj]
  have T : ∀ k, k < 3 → d[55 + 5 * n + k]!.toNat = ((hdrT pred).getD k 0).toNat := by
    intro k hk; rw [hd _ (by omega), hdr_T w h n pred k hk]
  -- SOF3 at 2
  have s1 := parseJpeg_sof d 2 999 {} n w h hn1 hn16 hw (by omega)
    (by rw [L0 2 (by omega)]; rfl) (by rw [L0 3 (by omega)]; rfl)
    (by unfold jbig16; rw [L0 4 (by omega), L0 5 (by omega)]; exact be16_hi _ (by omega))
    (by rw [L0 6 (by omega)]; rfl)
    (by unfold jbig16; rw [L0 7 (by omega), L0 8 (by omega)]; exact be16_hi _ hh)
    (by unfold jbig16; rw [L0 9 (by omega), L0 10 (by omega)]; exact be16_hi _ hw2)
    (by rw [L0 11 (by omega)]; exact u8_small _ (by omega))
    (fun c hc => by
      refine ⟨?_, ?_, ?_⟩
      · rw [show 2 + 10 + c * 3 = 12 + (3 * c + 0) by omega, F3 c 0 hc (by omega)]
        exact u8_small _ (by omega)
      · rw [show 2 + 10 + c * 3 + 1 = 12 + (3 * c + 1) by omega, F3 c 1 hc (by omega)]; rfl
      · rw [show 2 + 10 + c * 3 + 2 = 12 + (3 * c + 2) by omega, F3 c 2 hc (by omega)]; rfl)
  rw [show (1000 : Nat) = 999 + 1 from rfl, s1, show 2 + 2 + (8 + 3 * n) = 12 + 3 * n by omega]
  -- DHT at 12 + 3n
  have hMd : ∀ k, k < 34 → ((hdrM n).getD (4 + k) 0) = (encDht.drop 4).getD k 0 := by
    intro k hk
    unfold hdrM
    simp only [List.append_assoc]
    rw [getD_app_l _ _ _ (by rw [encDht_length]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hMe : ∀ k, k < 38 → (hdrM n).getD k 0 = encDht.getD k 0 := by
    intro k hk
    unfold hdrM
    simp only [List.append_assoc]
    exact getD_app_l _ _ _ (by rw [encDht_length]; omega)
  have s2 := parseJpeg_dht d (12 + 3 * n) 998
    { ({} : JpegInfo) with precision := 16, width := w, height := h, compIds := sofComps n }
    rfl rfl (by omega)
    (by rw [show 12 + 3 * n = 12 + 3 * n + 0 by rfl, M 0 (by omega), hMe 0 (by omega)]; decide)
    (by rw [M 1 (by omega), hMe 1 (by omega)]; decide)
    (by unfold jbig16; rw [M 2 (by omega), M 3 (by omega), hMe 2 (by omega), hMe 3 (by omega)]; decide)
    (fun k hk => by rw [show 12 + 3 * n + 4 + k = 12 + 3 * n + (4 + k) by omega,
      M (4 + k) (by omega), hMd k hk])
  rw [show (999 : Nat) = 998 + 1 from rfl, s2, show 12 + 3 * n + 2 + 36 = 50 + 3 * n by omega]
  -- SOS at 50 + 3n
  have hMs : ∀ k, 38 ≤ k → k < 43 → (hdrM n).getD k 0 =
      ([(0xFF : UInt8), 0xDA] ++ be16 (6 + 2 * n) ++ [UInt8.ofNat n]).getD (k - 38) 0 := by
    intro k hk1 hk2
    unfold hdrM
    simp only [List.append_assoc]
    rw [getD_app_r _ _ _ (by rw [encDht_length]; omega), encDht_length]
  have s3 := parseJpeg_sos d (50 + 3 * n) 997
    ({ precision := 16, width := w, height := h, compIds := sofComps n, tables := #[encSyms], tableCounts := #[encCounts] } : JpegInfo) n pred hn1 hn16 hp1 hp7 rfl rfl rfl (by omega)
    (by rw [show 50 + 3 * n = 12 + 3 * n + 38 by omega, M 38 (by omega), hMs 38 (by omega) (by omega)]; rfl)
    (by rw [show 50 + 3 * n + 1 = 12 + 3 * n + 39 by omega, M 39 (by omega), hMs 39 (by omega) (by omega)]; rfl)
    (by
      unfold jbig16
      rw [show 50 + 3 * n + 2 + 1 = 12 + 3 * n + 41 by omega, show 50 + 3 * n + 2 = 12 + 3 * n + 40 by omega,
        M 40 (by omega), M 41 (by omega), hMs 40 (by omega) (by omega), hMs 41 (by omega) (by omega)]
      exact be16_hi _ (by omega))
    (by rw [show 50 + 3 * n + 4 = 12 + 3 * n + 42 by omega, M 42 (by omega),
      hMs 42 (by omega) (by omega)]; exact u8_small _ (by omega))
    (fun i hi => by
      refine ⟨?_, ?_⟩
      · rw [show 50 + 3 * n + 5 + i * 2 = 55 + 3 * n + (2 * i + 0) by omega, F2 i 0 hi (by omega)]
        exact u8_small _ (by omega)
      · rw [show 50 + 3 * n + 6 + i * 2 = 55 + 3 * n + (2 * i + 1) by omega, F2 i 1 hi (by omega)]; rfl)
    (by rw [show 50 + 3 * n + 4 + 1 + n * 2 = 55 + 5 * n + 0 by omega, T 0 (by omega)]
        exact u8_small _ (by omega))
    (by rw [show 50 + 3 * n + 4 + 1 + n * 2 + 1 = 55 + 5 * n + 1 by omega, T 1 (by omega)]; rfl)
    (by rw [show 50 + 3 * n + 4 + 1 + n * 2 + 2 = 55 + 5 * n + 2 by omega, T 2 (by omega)]; rfl)
  rw [show (998 : Nat) = 997 + 1 from rfl]
  erw [s3]
  simp only [encInfoM, Option.some.injEq]
  congr 1
  omega

end Dng
