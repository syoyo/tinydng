import Dng.Codec.Ljpeg

/-!
# SOF11 / arithmetic-coded lossless differential pixel model

SOF11 is the arithmetic-coded differential (lossless) JPEG process.  This
module models the pixel-level reconstruction shared by that process: a
left/above predictor plus a signed differential, wrapped modulo 2^16, and a
sequential raster scan.  The arithmetic entropy decoder itself is outside
this subset; the marker is rejected by `parseJpeg`.
-/

namespace Dng

/-- Left/above predictor for the first DCT-free differential mode. -/
def sof11Predict (w : Nat) (samples : Array Nat) (idx : Nat) : Int :=
  let x := idx % w
  let y := idx / w
  let left : Int := if x == 0 then 0 else (samples[idx - 1]! : Int)
  let above : Int := if y == 0 then 0 else (samples[idx - w]! : Int)
  if x == 0 && y == 0 then 128
  else if x == 0 then above
  else left

/-- One SOF11 differential pixel: predictor + difference, wrapped to 16 bits. -/
def sof11Pixel (w : Nat) (samples : Array Nat) (idx : Nat) (diff : Int) : Nat :=
  ljpegWrap (sof11Predict w samples idx + diff)

private theorem foldl_push_size {α β : Type} (l : List α) (init : Array β)
    (f : Array β → α → β) :
    (l.foldl (fun a x => a.push (f a x)) init).size = init.size + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init.push (f init x))]
    simp [Array.size_push]
    omega

/-- Sequential SOF11 raster reconstruction. -/
def sof11Scan (w : Nat) (diffs : Array Int) : Array Nat :=
  (List.range diffs.size).foldl
    (fun samples i => samples.push (sof11Pixel w samples i (diffs.getD i 0))) #[]

theorem sof11Scan_size (w : Nat) (diffs : Array Int) :
    (sof11Scan w diffs).size = diffs.size := by
  unfold sof11Scan
  rw [foldl_push_size]
  simp [List.length_range]

private theorem foldl_push_mem {α β : Type} (l : List α) (f : Array β → α → β)
    (P : β → Prop) (hstep : ∀ (a : Array β) (x : α), (∀ v ∈ a, P v) → P (f a x)) :
    ∀ (init : Array β), (∀ v ∈ init, P v) →
      ∀ v ∈ l.foldl (fun a x => a.push (f a x)) init, P v := by
  induction l with
  | nil => intro init hinit; exact hinit
  | cons x xs ih =>
    intro init hinit
    simp only [List.foldl_cons]
    apply ih
    intro v hv
    rw [Array.mem_push] at hv
    rcases hv with hv | rfl
    · exact hinit v hv
    · exact hstep init x hinit

theorem ljpegWrap_lt_65536 (v : Int) : ljpegWrap v < 65536 := by
  unfold ljpegWrap
  have hnn : 0 ≤ v % 65536 := Int.emod_nonneg _ (by decide)
  have hlt : v % 65536 < 65536 := Int.emod_lt_of_pos _ (by decide)
  exact (Int.toNat_lt (n := 65536) hnn).mpr hlt

private theorem foldl_push2_size {α β : Type} (l : List α) (init : Array β)
    (f g : α → β) :
    (l.foldl (fun a x => (a.push (f x)).push (g x)) init).size =
      init.size + 2 * l.length := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih ((init.push (f x)).push (g x))]
    simp [Array.size_push]
    omega

private theorem foldl_push2_content (l : List Nat) (out : Array UInt8) :
    (l.foldl (fun out v => (out.push (UInt8.ofNat (v &&& 255))).push
        (UInt8.ofNat ((v >>> 8) &&& 255))) out).toList =
      out.toList ++ l.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, Array.toList_push, Array.toList_push, List.flatMap_cons]
    simp [List.append_assoc]

/-- End-to-end SOF11 pixel path: differential symbols -> sequential
predictor/reconstruction -> little-endian 16-bit sample bytes. -/
def sof11ScanBytes (w : Nat) (diffs : Array Int) : Array UInt8 :=
  (sof11Scan w diffs).toList.foldl (fun out v =>
    (out.push (UInt8.ofNat (v &&& 255))).push
      (UInt8.ofNat ((v >>> 8) &&& 255))) #[]

theorem sof11ScanBytes_size (w : Nat) (diffs : Array Int) :
    (sof11ScanBytes w diffs).size = 2 * diffs.size := by
  unfold sof11ScanBytes
  rw [foldl_push2_size]
  simp [sof11Scan_size]


theorem sof11Pixel_lt_65536 (w : Nat) (samples : Array Nat) (idx : Nat) (diff : Int) :
    sof11Pixel w samples idx diff < 65536 := by
  unfold sof11Pixel
  exact ljpegWrap_lt_65536 _


/-- Every reconstructed SOF11 sample stays in the 16-bit range. -/
theorem sof11Scan_lt_65536 (w : Nat) (diffs : Array Int) :
    ∀ v ∈ sof11Scan w diffs, v < 65536 := by
  unfold sof11Scan
  apply foldl_push_mem _ _ (fun v => v < 65536)
  · intro a x hmem
    exact sof11Pixel_lt_65536 w a x _
  · intro v hv
    simp at hv


/-- The predictor stays in the 16-bit range when every sample does. -/
theorem sof11Predict_bounds (w : Nat) (samples : Array Nat) (idx : Nat)
    (hbound : ∀ v ∈ samples, v < 65536) :
    0 ≤ sof11Predict w samples idx ∧ sof11Predict w samples idx < 65536 := by
  have hmem : ∀ (k : Nat), 0 ≤ (samples[k]! : Int) ∧ (samples[k]! : Int) < 65536 := by
    intro k
    have hlt : samples[k]! < 65536 := by
      by_cases hk : k < samples.size
      · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_getElem hk]
        exact hbound _ (Array.getElem_mem hk)
      · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_none (by omega : samples.size ≤ k)]
        show 0 < 65536
        omega
    constructor
    · exact Int.natCast_nonneg _
    · omega
  unfold sof11Predict
  dsimp only
  by_cases hxy : (idx % w == 0 && idx / w == 0) = true
  · rw [if_pos hxy]
    omega
  · rw [if_neg hxy]
    by_cases hx : (idx % w == 0) = true
    · rw [if_pos hx]
      by_cases hy : (idx / w == 0) = true
      · simp [hy]
      · simp [hy]
        exact (hmem _).2
    · rw [if_neg hx]
      simp [hx]
      exact (hmem _).2


private def sstep (w : Nat) (diffs : Array Int) (a : Array Nat) (i : Nat) : Array Nat :=
  a.push (sof11Pixel w a i (diffs.getD i 0))

private theorem sstep_eq (w : Nat) (d : Array Int) (a : Array Nat) (i : Nat) :
    sstep w d a i = a.push (sof11Pixel w a i (d.getD i 0)) := rfl

private theorem scan_eq (w : Nat) (diffs : Array Int) :
    sof11Scan w diffs = (List.range diffs.size).foldl (sstep w diffs) #[] := rfl

private theorem state_size (w : Nat) (diffs : Array Int) (n : Nat) :
    ((List.range n).foldl (sstep w diffs) #[]).size = n := by
  show ((List.range n).foldl
    (fun a i => a.push (sof11Pixel w a i (diffs.getD i 0))) #[]).size = n
  rw [foldl_push_size]
  simp [List.length_range]

private theorem get!_eq_of_getElem?_eq {s1 s2 : Array Nat} {j : Nat}
    (h : s1[j]? = s2[j]?) : s1[j]! = s2[j]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h,
    ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD]

private theorem predict_eq_of_prefix {s1 s2 : Array Nat} {idx : Nat}
    (h : ∀ j, j < idx → s1[j]? = s2[j]?) :
    sof11Predict w s1 idx = sof11Predict w s2 idx := by
  have hleft : ∀ (hx : ¬ (idx % w == 0) = true),
      s1[idx - 1]! = s2[idx - 1]! := fun hx => by
    have hpos : 0 < idx := by
      rcases Nat.eq_zero_or_pos idx with h0 | h0
      · subst h0; simp at hx
      · exact h0
    exact get!_eq_of_getElem?_eq (h (idx - 1) (by omega))
  have habove : ∀ (hy : ¬ (idx / w == 0) = true),
      s1[idx - w]! = s2[idx - w]! := fun hy => by
    have hge : w ≤ idx := by
      rcases Nat.lt_or_ge idx w with hlt | hge
      · exfalso
        have h0 : idx / w = 0 := Nat.div_eq_of_lt hlt
        rw [h0] at hy
        simp at hy
      · exact hge
    have hw : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0; simp at hy
      · exact h0
    exact get!_eq_of_getElem?_eq (h (idx - w) (by omega))
  unfold sof11Predict
  dsimp only
  by_cases hxy : (idx % w == 0 && idx / w == 0) = true
  · simp [hxy]
  · by_cases hx : (idx % w == 0) = true
    · by_cases hy : (idx / w == 0) = true
      · simp [hxy, hx, hy]
      · simp [hxy, hx, hy]
        rw [habove hy]
    · by_cases hy : (idx / w == 0) = true
      · simp [hxy, hx, hy]
        rw [hleft hx]
      · simp [hxy, hx, hy]
        rw [hleft hx]

private theorem fold_agree (w : Nat) :
    ∀ (d1 d2 : Array Int) (n : Nat), (∀ j, j < n → d1.getD j 0 = d2.getD j 0) →
      (List.range n).foldl (sstep w d1) #[] = (List.range n).foldl (sstep w d2) #[] := by
  intro d1 d2 n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append, List.foldl_append,
      ih (fun j hj => h j (by omega))]
    simp only [List.foldl_cons, List.foldl_nil, sstep_eq, h n (by omega)]

private theorem fold_prefix (w : Nat) (diffs : Array Int) :
    ∀ (l : List Nat) (a : Array Nat),
      a.toList <+: (l.foldl (sstep w diffs) a).toList := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    have h1 : a.toList <+: (a.push (sof11Pixel w a x (diffs.getD x 0))).toList := by
      rw [Array.toList_push]
      exact List.prefix_append _ _
    exact h1.trans (ih _)

private theorem fold_prefix_range (w : Nat) (diffs : Array Int) {n m : Nat} (h : n ≤ m) :
    ((List.range n).foldl (sstep w diffs) #[]).toList <+:
      ((List.range m).foldl (sstep w diffs) #[]).toList := by
  have hm : m = n + (m - n) := by omega
  rw [hm, List.range_add, List.foldl_append]
  exact fold_prefix w diffs _ _

private theorem get!_eq_of_prefix {a b : Array Nat} (h : a.toList <+: b.toList)
    {i : Nat} (hi : i < a.size) : b[i]! = a[i]! := by
  have hb : i < b.size := by
    have hle := List.IsPrefix.length_le h
    simp only [Array.length_toList] at hle
    omega
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  rw [← Array.getElem_toList (h := by simpa using hb),
    ← Array.getElem_toList (h := by simpa using hi)]
  exact (List.IsPrefix.getElem h (by simpa using hi)).symm

/-- The decoder state before index `n` is the scan of the first `n`
differentials. -/
theorem sof11Scan_extract (w : Nat) (diffs : Array Int) {n : Nat} (hn : n ≤ diffs.size) :
    (List.range n).foldl (sstep w diffs) #[] = sof11Scan w (diffs.extract 0 n) := by
  rw [scan_eq]
  rw [show (diffs.extract 0 n).size = n from by rw [Array.size_extract]; omega]
  exact (fold_agree w diffs (diffs.extract 0 n) n (fun j hj => by
    have hq : (diffs.extract 0 n)[j]? = diffs[j]? := by
      rw [Array.getElem?_extract, if_pos (by omega : j < min n diffs.size - 0)]
      simp
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hq]))

/-- Element characterization of the SOF11 scan: the value at index `i` is the
pixel computed from the scan of the first `i` differentials. -/
theorem sof11Scan_get! (w : Nat) (diffs : Array Int) {i : Nat} (hi : i < diffs.size) :
    (sof11Scan w diffs)[i]! =
      sof11Pixel w (sof11Scan w (diffs.extract 0 i)) i (diffs.getD i 0) := by
  have hstate : (List.range i).foldl (sstep w diffs) #[] =
      sof11Scan w (diffs.extract 0 i) := sof11Scan_extract w diffs (by omega)
  have hS : (sof11Scan w (diffs.extract 0 i)).size = i := by
    rw [sof11Scan_size, Array.size_extract]
    omega
  have hpre := fold_prefix_range w diffs (n := i + 1) (m := diffs.size) (by omega)
  have hget := get!_eq_of_prefix hpre (i := i) (by rw [state_size]; omega)
  rw [scan_eq, hget, List.range_succ, List.foldl_append, hstate]
  simp only [List.foldl_cons, List.foldl_nil, sstep_eq]
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    if_pos (by rw [hS])]
  rfl


/-- The first `n` scanned samples are the scan of the first `n`
differentials. -/
theorem sof11Scan_extract_eq (w : Nat) (diffs : Array Int) {n : Nat} (hn : n ≤ diffs.size) :
    (sof11Scan w diffs).extract 0 n = sof11Scan w (diffs.extract 0 n) := by
  apply Array.toList_inj.mp
  rw [Array.toList_extract]
  show (sof11Scan w diffs).toList.take n = (sof11Scan w (diffs.extract 0 n)).toList
  rw [← sof11Scan_extract w diffs hn, scan_eq]
  have hpre := fold_prefix_range w diffs hn
  have hlen : ((List.range n).foldl (sstep w diffs) #[]).toList.length = n := by
    rw [Array.length_toList, state_size]
  have htake := List.prefix_iff_eq_take.mp hpre
  rw [hlen] at htake
  exact htake.symm


/-- In-bounds `get!` is `getElem`. -/
private theorem get!_eq_getElem_of_lt {α : Type} [Inhabited α] {a : Array α} {i : Nat}
    (h : i < a.size) : a[i]! = a[i] := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

/-- In-bounds element characterization of the SOF11 scan. -/
theorem sof11Scan_getElem (w : Nat) (diffs : Array Int) {i : Nat} (hi : i < diffs.size) :
    (sof11Scan w diffs)[i]'(by rw [sof11Scan_size]; exact hi) =
      sof11Pixel w (sof11Scan w (diffs.extract 0 i)) i (diffs.getD i 0) := by
  have hsize : (sof11Scan w diffs).size = diffs.size := sof11Scan_size w diffs
  rw [← get!_eq_getElem_of_lt (a := sof11Scan w diffs) (i := i) (by rw [hsize]; exact hi)]
  exact sof11Scan_get! w diffs hi


/-- In-bounds scan value and predictor bounds: the sample is a 16-bit value
and the predictor that produced it is in range too. -/
theorem sof11Scan_getElem_bounds (w : Nat) (diffs : Array Int) {i : Nat}
    (hi : i < diffs.size) :
    (sof11Scan w diffs)[i]'(by rw [sof11Scan_size]; exact hi) < 65536 ∧
      0 ≤ sof11Predict w (sof11Scan w (diffs.extract 0 i)) i ∧
      sof11Predict w (sof11Scan w (diffs.extract 0 i)) i < 65536 := by
  have hpre : ∀ v ∈ sof11Scan w (diffs.extract 0 i), v < 65536 :=
    sof11Scan_lt_65536 w _
  have hpred := sof11Predict_bounds w (sof11Scan w (diffs.extract 0 i)) i hpre
  refine ⟨?_, hpred⟩
  rw [sof11Scan_getElem w diffs hi]
  exact sof11Pixel_lt_65536 w _ i _

/-- Every in-bounds scanned sample is a 16-bit value. -/
theorem sof11Scan_getElem_lt_65536 (w : Nat) (diffs : Array Int) {i : Nat}
    (hi : i < diffs.size) :
    (sof11Scan w diffs)[i]'(by rw [sof11Scan_size]; exact hi) < 65536 :=
  (sof11Scan_getElem_bounds w diffs hi).1



private theorem flatMap_pair_getElem? (l : List Nat) (f g : Nat → UInt8) :
    ∀ i,
      (l.flatMap (fun v => [f v, g v]))[2 * i]? = (l[i]?).map f ∧
      (l.flatMap (fun v => [f v, g v]))[2 * i + 1]? = (l[i]?).map g := by
  intro i
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp
    | succ j =>
      have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
      have e2 : 2 * (j + 1) + 1 = 2 * j + 2 + 1 := by omega
      rw [e2, e1, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      have e3 : 2 * j + 2 - 2 = 2 * j := by omega
      have e4 : 2 * j + 2 + 1 - 2 = 2 * j + 1 := by omega
      rw [e3, e4]
      simpa using ih j

/-- Byte-level content of the SOF11 scan: each sample contributes its low
byte followed by its high byte (little endian). -/
theorem sof11ScanBytes_toList (w : Nat) (diffs : Array Int) :
    (sof11ScanBytes w diffs).toList =
      (sof11Scan w diffs).toList.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) := by
  unfold sof11ScanBytes
  rw [foldl_push2_content]
  simp

/-- Every output byte of the SOF11 byte path is the low or high byte of some
scanned sample. -/
theorem sof11ScanBytes_mem (w : Nat) (diffs : Array Int) {b : UInt8}
    (hb : b ∈ (sof11ScanBytes w diffs).toList) :
    ∃ v ∈ (sof11Scan w diffs).toList,
      b = UInt8.ofNat (v &&& 255) ∨ b = UInt8.ofNat ((v >>> 8) &&& 255) := by
  rw [sof11ScanBytes_toList] at hb
  rw [List.mem_flatMap] at hb
  obtain ⟨v, hv, hb⟩ := hb
  refine ⟨v, hv, ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl


/-- Indexed byte-pair form: the bytes at `2i` and `2i+1` are the low and high
bytes of the `i`-th sample (both sides are `none` past the end). -/
theorem sof11ScanBytes_getElem? (w : Nat) (diffs : Array Int) (i : Nat) :
    (sof11ScanBytes w diffs).toList[2 * i]? =
      ((sof11Scan w diffs).toList[i]?).map (fun v => UInt8.ofNat (v &&& 255)) ∧
    (sof11ScanBytes w diffs).toList[2 * i + 1]? =
      ((sof11Scan w diffs).toList[i]?).map (fun v => UInt8.ofNat ((v >>> 8) &&& 255)) := by
  rw [sof11ScanBytes_toList]
  exact flatMap_pair_getElem? _ _ _ _

/-- The little-endian byte pair reconstructs a 16-bit sample. -/
theorem sample_low_high (v : Nat) (h : v < 65536) :
    (v &&& 255) + ((v >>> 8) &&& 255) * 256 = v := by
  have h1 : v &&& 255 = v % 256 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : Nat) ^ 8 = 256 by decide]
  have h2 : (v >>> 8) &&& 255 = v / 256 % 256 := by
    rw [Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ 8 = 256 by decide]
  rw [h1, h2]
  omega


/-- Reading a masked byte back as a Nat. -/
theorem uint8_ofNat_and_255_toNat (v : Nat) :
    (UInt8.ofNat (v &&& 255)).toNat = v &&& 255 := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow v (by decide : 255 < 2 ^ 8))

/-- The little-endian byte pair at `2i`/`2i+1` reconstructs the `i`-th
scanned sample. -/
theorem sof11ScanBytes_pair_toNat (w : Nat) (diffs : Array Int) {i : Nat}
    (hi : i < (sof11Scan w diffs).size) :
    ((sof11ScanBytes w diffs).toList[2 * i]!).toNat +
      ((sof11ScanBytes w diffs).toList[2 * i + 1]!).toNat * 256 =
        (sof11Scan w diffs)[i] := by
  have hsize : (sof11Scan w diffs).size = diffs.size := sof11Scan_size w diffs
  have hi' : i < diffs.size := by omega
  have hsamp : (sof11Scan w diffs).toList[i]? =
      some ((sof11Scan w diffs)[i]'(by simpa using hi)) := by
    rw [List.getElem?_eq_getElem (by simpa using hi), Array.getElem_toList]
  obtain ⟨hlo, hhi⟩ := sof11ScanBytes_getElem? w diffs i
  rw [hsamp] at hlo hhi
  have hlo' : (sof11ScanBytes w diffs).toList[2 * i]! =
      UInt8.ofNat ((sof11Scan w diffs)[i] &&& 255) := by
    rw [LawfulGetElem.getElem!_def, hlo]
    rfl
  have hhi' : (sof11ScanBytes w diffs).toList[2 * i + 1]! =
      UInt8.ofNat (((sof11Scan w diffs)[i] >>> 8) &&& 255) := by
    rw [LawfulGetElem.getElem!_def, hhi]
    rfl
  rw [hlo', hhi', uint8_ofNat_and_255_toNat, uint8_ofNat_and_255_toNat]
  exact sample_low_high _ (sof11Scan_getElem_lt_65536 w diffs hi')


/-- The byte encoding is injective on 16-bit samples: equal byte output
means the scans agree. -/
theorem sof11ScanBytes_inj (w : Nat) {d1 d2 : Array Int}
    (h1 : ∀ v ∈ (sof11Scan w d1).toList, v < 65536)
    (h2 : ∀ v ∈ (sof11Scan w d2).toList, v < 65536)
    (h : sof11ScanBytes w d1 = sof11ScanBytes w d2) :
    sof11Scan w d1 = sof11Scan w d2 := by
  have hsize : (sof11Scan w d1).size = (sof11Scan w d2).size := by
    rw [sof11Scan_size, sof11Scan_size]
    have hsz := congrArg Array.size h
    rw [sof11ScanBytes_size, sof11ScanBytes_size] at hsz
    omega
  apply Array.toList_inj.mp
  apply List.ext_getElem
  · simpa using hsize
  · intro i hi1 hi2
    have hbytes : (sof11ScanBytes w d1).toList = (sof11ScanBytes w d2).toList := by rw [h]
    have bl := flatMap_pair_getElem? (sof11Scan w d1).toList
      (fun v => UInt8.ofNat (v &&& 255)) (fun v => UInt8.ofNat ((v >>> 8) &&& 255)) i
    have br := flatMap_pair_getElem? (sof11Scan w d2).toList
      (fun v => UInt8.ofNat (v &&& 255)) (fun v => UInt8.ofNat ((v >>> 8) &&& 255)) i
    have hlow := congrArg (fun l => l[2 * i]?) hbytes
    rw [show (sof11ScanBytes w d1).toList = (sof11Scan w d1).toList.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) from
      sof11ScanBytes_toList w d1] at hlow
    rw [show (sof11ScanBytes w d2).toList = (sof11Scan w d2).toList.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) from
      sof11ScanBytes_toList w d2] at hlow
    rw [bl.1, br.1, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hlow
    have hhigh := congrArg (fun l => l[2 * i + 1]?) hbytes
    rw [show (sof11ScanBytes w d1).toList = (sof11Scan w d1).toList.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) from
      sof11ScanBytes_toList w d1] at hhigh
    rw [show (sof11ScanBytes w d2).toList = (sof11Scan w d2).toList.flatMap
        (fun v => [UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]) from
      sof11ScanBytes_toList w d2] at hhigh
    rw [bl.2, br.2, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hhigh
    have hlow' : (sof11Scan w d1).toList[i] &&& 255 = (sof11Scan w d2).toList[i] &&& 255 := by
      have := congrArg UInt8.toNat (Option.some.inj hlow)
      rw [uint8_ofNat_and_255_toNat, uint8_ofNat_and_255_toNat] at this
      exact this
    have hhigh' : ((sof11Scan w d1).toList[i] >>> 8) &&& 255 =
        ((sof11Scan w d2).toList[i] >>> 8) &&& 255 := by
      have := congrArg UInt8.toNat (Option.some.inj hhigh)
      rw [uint8_ofNat_and_255_toNat, uint8_ofNat_and_255_toNat] at this
      exact this
    have hs := sample_low_high (sof11Scan w d1).toList[i] (h1 _ (List.getElem_mem hi1))
    have ht := sample_low_high (sof11Scan w d2).toList[i] (h2 _ (List.getElem_mem hi2))
    calc (sof11Scan w d1).toList[i]
        = ((sof11Scan w d1).toList[i] &&& 255) + (((sof11Scan w d1).toList[i] >>> 8) &&& 255) * 256 := hs.symm
      _ = ((sof11Scan w d2).toList[i] &&& 255) + (((sof11Scan w d2).toList[i] >>> 8) &&& 255) * 256 := by rw [hlow', hhigh']
      _ = (sof11Scan w d2).toList[i] := ht


/-- Array-level indexed byte-pair form: for an in-bounds sample index, the
bytes at `2i`/`2i+1` are the low/high bytes of that sample. -/
theorem sof11ScanBytes_getElem (w : Nat) (diffs : Array Int) {i : Nat}
    (hi : i < (sof11Scan w diffs).size) :
    (sof11ScanBytes w diffs)[2 * i]'(by
        rw [sof11ScanBytes_size]; have := sof11Scan_size w diffs; omega) =
      UInt8.ofNat (((sof11Scan w diffs)[i]'hi) &&& 255) ∧
    (sof11ScanBytes w diffs)[2 * i + 1]'(by
        rw [sof11ScanBytes_size]; have := sof11Scan_size w diffs; omega) =
      UInt8.ofNat ((((sof11Scan w diffs)[i]'hi) >>> 8) &&& 255) := by
  have h2i : 2 * i < (sof11ScanBytes w diffs).size := by
    rw [sof11ScanBytes_size]
    have := sof11Scan_size w diffs
    omega
  have h2i1 : 2 * i + 1 < (sof11ScanBytes w diffs).size := by
    rw [sof11ScanBytes_size]
    have := sof11Scan_size w diffs
    omega
  have hp := sof11ScanBytes_getElem? w diffs i
  have hs : (sof11Scan w diffs).toList[i]? = some ((sof11Scan w diffs)[i]'hi) := by
    rw [List.getElem?_eq_getElem (by simpa using hi), Array.getElem_toList]
  rw [hs] at hp
  obtain ⟨h1, h2⟩ := hp
  constructor
  · have hq : (sof11ScanBytes w diffs).toList[2 * i]? =
        some ((sof11ScanBytes w diffs)[2 * i]'h2i) := by
      rw [List.getElem?_eq_getElem (by simpa using h2i), Array.getElem_toList]
    rw [h1] at hq
    exact (Option.some.inj hq).symm
  · have hq : (sof11ScanBytes w diffs).toList[2 * i + 1]? =
        some ((sof11ScanBytes w diffs)[2 * i + 1]'h2i1) := by
      rw [List.getElem?_eq_getElem (by simpa using h2i1), Array.getElem_toList]
    rw [h2] at hq
    exact (Option.some.inj hq).symm


/-- The first sample's predictor is the 128 seed. -/
theorem sof11Predict_zero (w : Nat) (samples : Array Nat) :
    sof11Predict w samples 0 = 128 := by
  simp [sof11Predict]

/-- For zero width the predictor is the seed at index 0 and the previous
sample elsewhere. -/
theorem sof11Predict_w_zero (samples : Array Nat) (idx : Nat) :
    sof11Predict 0 samples idx = if idx == 0 then 128 else (samples[idx - 1]! : Int) := by
  cases idx with
  | zero => simp [sof11Predict]
  | succ i => simp [sof11Predict, Nat.mod_zero, Nat.div_zero]


/-- In the first row the predictor is the left neighbour (or the seed). -/
theorem sof11Predict_first_row (w : Nat) (samples : Array Nat) {idx : Nat}
    (hidx : idx < w) :
    sof11Predict w samples idx = if idx == 0 then 128 else (samples[idx - 1]! : Int) := by
  unfold sof11Predict
  rw [Nat.mod_eq_of_lt hidx, Nat.div_eq_of_lt hidx]
  by_cases h0 : idx == 0
  · simp [h0]
  · simp [h0]

/-- In the first column the predictor is the sample above (or the seed). -/
theorem sof11Predict_first_col (w : Nat) (hw : 0 < w) (samples : Array Nat) (y : Nat) :
    sof11Predict w samples (y * w) =
      if y == 0 then 128 else (samples[(y - 1) * w]! : Int) := by
  unfold sof11Predict
  rw [Nat.mul_mod_left, Nat.mul_div_left _ hw]
  by_cases h0 : y == 0
  · simp [h0]
  · have hy : y ≠ 0 := by simpa using h0
    have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy
    have hidx : y * w - w = (y - 1) * w := by
      rw [Nat.sub_mul, Nat.one_mul]
    simp [h0, hidx]


/-- The first scanned sample is the seed plus the first differential. -/
theorem sof11Scan_zero (w : Nat) (diffs : Array Int) (h : 0 < diffs.size) :
    (sof11Scan w diffs)[0]'(by rw [sof11Scan_size]; exact h) =
      ljpegWrap (128 + diffs.getD 0 0) := by
  rw [sof11Scan_getElem w diffs h]
  unfold sof11Pixel
  rw [sof11Predict_zero]

end Dng
