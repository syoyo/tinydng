import Dng.Document
import Dng.Proofs.Segments
import Dng.Proofs.Format

/-!
# Parser-level IFD/EXIF offset invariants
-/

namespace Dng

theorem parseExifInto_out_of_range {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {img : ImageInfo} (h : doc.data.size ≤ off) :
    parseExifInto doc off ifdIndex img =
      .error { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := 0x8769,
               offset := off.toUInt64, message := "EXIF IFD out of range" } := by
  unfold parseExifInto
  rw [if_pos (show off >= doc.data.size by omega)]
  rfl

theorem parseExifInto_off_lt {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {img out : ImageInfo}
    (h : parseExifInto doc off ifdIndex img = .ok out) :
    off < doc.data.size := by
  by_cases hs : off < doc.data.size
  · exact hs
  · have hge : doc.data.size ≤ off := by omega
    rw [parseExifInto_out_of_range hge] at h
    simp at h

theorem parseIFD_out_of_range {doc : Document} {off : Nat} {ifdIndex : UInt32}
    (h : doc.data.size ≤ off) :
    parseIFD doc off ifdIndex =
      .error { status := .bounds, stage := .ifd, ifd := ifdIndex,
               offset := off.toUInt64, message := "IFD offset out of range" } := by
  unfold parseIFD
  rw [if_pos (show off >= doc.data.size by omega)]
  rfl

theorem parseIFD_off_lt {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {out : ParsedIFD} (h : parseIFD doc off ifdIndex = .ok out) :
    off < doc.data.size := by
  by_cases hs : off < doc.data.size
  · exact hs
  · have hge : doc.data.size ≤ off := by omega
    rw [parseIFD_out_of_range hge] at h
    simp at h

/-! ## `readU64Array` success contract (P3.1) -/

/-- `Entry.payload` returns exactly `count * typeSize` bytes. -/
theorem payload_size_eq {e : Entry} {doc : Document} {p : ByteArray}
    (h : e.payload doc = some p) : p.size = e.count.toNat * e.typeSize := by
  unfold Entry.payload at h
  by_cases hts : e.typeSize = 0
  · simp [hts] at h
  · have hb : (e.typeSize == 0) = false := by simp [hts]
    simp only [hb, if_false, Bool.false_eq_true] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [ByteArray.size_extract]; omega
    · simp at h

/-- A `payload` result lies inside the document buffer. -/
theorem payload_dataOff_le {e : Entry} {doc : Document} {p : ByteArray}
    (h : e.payload doc = some p) :
    e.dataOff + e.count.toNat * e.typeSize ≤ doc.data.size := by
  unfold Entry.payload at h
  by_cases hts : e.typeSize = 0
  · have hb : (e.typeSize == 0) = true := by simp [hts]
    simp [hb] at h
  · have hb : (e.typeSize == 0) = false := by simp [hts]
    simp only [hb, if_false, Bool.false_eq_true] at h
    split at h
    · rename_i hle; exact hle
    · simp at h

/-- `readU64Array` rejects a count above the cap. -/
theorem readU64Array_guard {e : Entry} {doc : Document} {max : Nat} {ifdIndex : UInt32}
    (h : e.count.toNat > max) :
    readU64Array e doc max ifdIndex =
      .error { status := .bounds, stage := .ifd, ifd := ifdIndex, tag := e.tag,
               message := "array count exceeds cap" } := by
  unfold readU64Array
  simp only [h, if_true]
  split <;> rfl

/-- A successful `readU64Array` returns exactly `count` values, capped at `max`. -/
theorem readU64Array_count_le {e : Entry} {doc : Document} {max : Nat}
    {ifdIndex : UInt32} {vals : Array UInt64}
    (h : readU64Array e doc max ifdIndex = .ok vals) :
    vals.size = e.count.toNat ∧ e.count.toNat ≤ max := by
  have hgt : ¬ e.count.toNat > max := by
    intro hgt
    rw [readU64Array_guard hgt] at h; simp at h
  unfold readU64Array at h
  simp only [hgt, if_false, pure, Except.pure] at h
  by_cases hz : e.count.toNat == 0
  · simp only [hz, if_true, Except.ok.injEq] at h
    subst h
    simp only [beq_iff_eq] at hz
    exact ⟨by simp [hz], by omega⟩
  · simp only [hz, if_false] at h
    cases hp : e.payload doc with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h
      by_cases hlt : p.size < e.count.toNat * e.typeSize
      · simp only [hlt, if_true, bind, Except.bind] at h
        exact absurd h (by simp)
      · simp only [hlt, if_false, bind, Except.bind] at h
        cases hu : e.uints doc max with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          by_cases hne : (u.size != e.count.toNat) = true
          · simp only [hne, if_true, bind, Except.bind] at h
            exact absurd h (by simp)
          · have hne' : u.size = e.count.toNat := by simpa using hne
            simp only [hne, if_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at h
            simp only [Except.ok.injEq] at h
            subst h
            exact ⟨hne', by omega⟩

/-- A successful `readU64Array` with a non-empty count reads within the file. -/
theorem readU64Array_extent {e : Entry} {doc : Document} {max : Nat}
    {ifdIndex : UInt32} {vals : Array UInt64}
    (h : readU64Array e doc max ifdIndex = .ok vals) (hpos : 0 < e.count.toNat) :
    e.dataOff + e.count.toNat * e.typeSize ≤ doc.data.size := by
  have hgt : ¬ e.count.toNat > max := by
    intro hgt; rw [readU64Array_guard hgt] at h; simp at h
  unfold readU64Array at h
  simp only [hgt, if_false, pure, Except.pure] at h
  have hz : (e.count.toNat == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hz, if_false] at h
  cases hp : e.payload doc with
  | none => simp [hp] at h
  | some p => exact payload_dataOff_le hp

/-! ## SubIFD cap (P3.2) -/

/-- `applyEntry` preserves the `subIFDs.size ≤ 4096` invariant (the only tag
that writes `subIFDs`, `0x014A`, reads at most `4096` offsets). -/
theorem applyEntry_subIFDs_size_le {doc : Document} {ifdIndex : UInt32}
    {st st' : ParsedIFD} {e : Entry}
    (h : applyEntry doc ifdIndex st e = .ok st') (hin : st.subIFDs.size ≤ 4096) :
    st'.subIFDs.size ≤ 4096 := by
  unfold applyEntry at h
  split at h
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [bind, Except.bind] at h; split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (exact hin))
  all_goals (simp only [Array.size_map])
  all_goals (first
    | (exact hin)
    | (have hc := readU64Array_count_le
        (show readU64Array e doc 4096 ifdIndex = .ok _ from by assumption); omega))

/-! ## Fixed-capacity metadata bundle (P3.3) -/

/-- A `List.foldl` of `Array`-preserving steps preserves the array size. -/
private theorem foldl_arr_size_pres {α β : Type} (l : List α) (f : Array β → α → Array β)
    (hf : ∀ b x, (f b x).size = b.size) (init : Array β) :
    (l.foldl f init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, hf init x]

/-- `mergeFixed` always yields an array of the fixed capacity. -/
theorem mergeFixed_size {α : Type} [Inhabited α] (old vals : Array α) (n : Nat) (d : α) :
    (mergeFixed old vals n d).size = n := by
  unfold mergeFixed
  rw [foldl_arr_size_pres _ _ (fun a i => by split <;> simp) (pad old n d), pad_size]

/-- Bundled fixed-capacity invariant for the metadata arrays that the C library
stores at fixed size (CFA pattern, matrices, levels, tone curve, etc.). -/
structure MetaOk (img : ImageInfo) : Prop where
  cfa_pattern : img.cfa.pattern.size = 16
  cfa_planeColor : img.cfa.planeColor.size = 4
  raw_blackLevel : img.raw.blackLevel.size = 4
  raw_whiteLevel : img.raw.whiteLevel.size = 4
  raw_colorMatrix1 : img.raw.colorMatrix1.size = 9
  raw_colorMatrix2 : img.raw.colorMatrix2.size = 9
  raw_forwardMatrix1 : img.raw.forwardMatrix1.size = 9
  raw_forwardMatrix2 : img.raw.forwardMatrix2.size = 9
  raw_cameraCalibration1 : img.raw.cameraCalibration1.size = 9
  raw_cameraCalibration2 : img.raw.cameraCalibration2.size = 9
  raw_analogBalance : img.raw.analogBalance.size = 3
  raw_asShotNeutral : img.raw.asShotNeutral.size = 3
  raw_dngVersion : img.raw.dngVersion.size = 4
  raw_activeArea : img.raw.activeArea.size = 4
  raw_profileToneCurve : img.raw.profileToneCurve.size = 64
  raw_noiseProfile : img.raw.noiseProfile.size = 8
  raw_cr2Slices : img.raw.cr2Slices.size = 3

theorem metaOk_default : MetaOk ({} : ImageInfo) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ## Opcode-list invariants (P3.6) -/

/-- `applyOpcodeExtra` never touches the opcode array (it only appends to
`warps`/`vignettes`/`gainmaps`). -/
theorem applyOpcodeExtra_opcodes (p : ByteArray) (l : UInt32) (id : UInt32)
    (off nbytes : Nat) (acc : ImageInfo) :
    (applyOpcodeExtra p l id off nbytes acc).raw.opcodes = acc.raw.opcodes := by
  unfold applyOpcodeExtra
  dsimp only
  repeat (first | split | rfl)

/-- `applyOpcodeExtra` preserves the fixed-capacity metadata bundle. -/
theorem applyOpcodeExtra_preserves_metaOk (p : ByteArray) (l : UInt32) (id : UInt32)
    (off nbytes : Nat) (acc : ImageInfo) (hin : MetaOk acc) :
    MetaOk (applyOpcodeExtra p l id off nbytes acc) := by
  unfold applyOpcodeExtra
  dsimp only
  repeat (first | split | exact ⟨hin.1, hin.2, hin.3, hin.4, hin.5, hin.6, hin.7, hin.8, hin.9, hin.10, hin.11, hin.12, hin.13, hin.14, hin.15, hin.16, hin.17⟩)

/-- Pushing an opcode preserves the fixed-capacity bundle (the update only
touches the opcode array, which `MetaOk` does not constrain). -/
theorem metaOk_push (acc : ImageInfo) (op : Opcode) (hin : MetaOk acc) :
    MetaOk ({ acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push op } }) :=
  ⟨hin.1, hin.2, hin.3, hin.4, hin.5, hin.6, hin.7, hin.8, hin.9, hin.10, hin.11,
    hin.12, hin.13, hin.14, hin.15, hin.16, hin.17⟩

/-- The opcode worker pushes at most one opcode per step, so the accumulated
opcode count grows by at most the remaining budget. -/
theorem go_opcodes_le (p : ByteArray) (l : UInt32) (num : Nat) :
    ∀ (d pos off : Nat) (acc : ImageInfo), d = num - pos →
      (parseOpcodeListGo p l num pos off acc).raw.opcodes.size
        ≤ acc.raw.opcodes.size + d := by
  intro d
  induction d with
  | zero =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    split
    · omega
    · omega
  | succ d ih =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    dsimp only
    split
    · omega
    · split
      · omega
      · split
        · omega
        · have hrec := ih (pos + 1) (off + 16 + (decU32 true p (off + 12)).toNat)
              (applyOpcodeExtra p l (decU32 true p off) (off + 16) (decU32 true p (off + 12)).toNat { acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push { list := l, id := decU32 true p off, version := decU32 true p (off + 4), flags := decU32 true p (off + 8), params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) } } }) (by omega)
          have hsz : ({ acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push { list := l, id := decU32 true p off, version := decU32 true p (off + 4), flags := decU32 true p (off + 8), params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) } } }).raw.opcodes.size = acc.raw.opcodes.size + 1 := by
            simp only [Array.size_push]
          rw [applyOpcodeExtra_opcodes] at hrec
          exact Nat.le_trans hrec (by rw [hsz]; omega)

/-- The opcode worker preserves the fixed-capacity metadata bundle. -/
theorem go_metaOk (p : ByteArray) (l : UInt32) (num : Nat) :
    ∀ (d pos off : Nat) (acc : ImageInfo), d = num - pos → MetaOk acc →
      MetaOk (parseOpcodeListGo p l num pos off acc) := by
  intro d
  induction d with
  | zero =>
    intro pos off acc hd hin
    unfold parseOpcodeListGo
    split
    · exact hin
    · exact absurd hd (by omega)
  | succ d ih =>
    intro pos off acc hd hin
    unfold parseOpcodeListGo
    dsimp only
    split
    · exact hin
    · split
      · exact hin
      · split
        · exact hin
        · have hin1 := metaOk_push acc { list := l, id := decU32 true p off, version := decU32 true p (off + 4), flags := decU32 true p (off + 8), params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) } hin
          have hrec := ih (pos + 1) (off + 16 + (decU32 true p (off + 12)).toNat)
              (applyOpcodeExtra p l (decU32 true p off) (off + 16) (decU32 true p (off + 12)).toNat ({ acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push { list := l, id := decU32 true p off, version := decU32 true p (off + 4), flags := decU32 true p (off + 8), params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) } } })) (by omega)
              (applyOpcodeExtra_preserves_metaOk p l (decU32 true p off) (off + 16) (decU32 true p (off + 12)).toNat _ hin1)
          dsimp only at hrec
          exact hrec

theorem parseOpcodeList_preserves_metaOk (l : UInt32) (p : ByteArray) (img : ImageInfo)
    (hin : MetaOk img) : MetaOk (parseOpcodeList l p img) := by
  unfold parseOpcodeList
  dsimp only
  split
  · exact hin
  · split
    · exact hin
    · exact go_metaOk p l (decU32 true p 0).toNat (decU32 true p 0).toNat 0 4 img rfl hin

theorem parseOpcodeList_opcodes_le (l : UInt32) (p : ByteArray) (img : ImageInfo) :
    (parseOpcodeList l p img).raw.opcodes.size ≤ img.raw.opcodes.size + 64 := by
  unfold parseOpcodeList
  dsimp only
  split
  · omega
  · split
    · omega
    · have h64 : (decU32 true p 0).toNat ≤ 64 := by
        have h1 : maxOpcodes = 64 := rfl
        omega
      have h := go_opcodes_le p l (decU32 true p 0).toNat (decU32 true p 0).toNat 0 4 img rfl
      omega

/-- Every opcode in `out` is either already in `acc` or has params bounded by
the opcode-list payload `p`. -/
def OpcodeExtentRel (p : ByteArray) (acc out : ImageInfo) : Prop :=
  ∀ op ∈ out.raw.opcodes, op ∈ acc.raw.opcodes ∨ op.params.size ≤ p.size

theorem opcodeExtentRel_trans {p : ByteArray} {a b c : ImageInfo}
    (hab : OpcodeExtentRel p a b) (hbc : OpcodeExtentRel p b c) :
    OpcodeExtentRel p a c := by
  intro op hop
  rcases hbc op hop with h | h
  · rcases hab op h with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  · exact Or.inr h

/-- Pushing one opcode preserves the extent invariant when its params fit. -/
theorem opcodeExtentRel_push (p : ByteArray) (acc : ImageInfo) (op : Opcode)
    (hop : op.params.size ≤ p.size) :
    OpcodeExtentRel p acc (pushOpcode acc op) := by
  intro o ho
  simp only [pushOpcode, Array.mem_push] at ho
  rcases ho with ho | rfl
  · exact Or.inl ho
  · exact Or.inr hop

/-- The opcode worker only appends opcodes whose params lie inside the payload. -/
theorem go_extent (p : ByteArray) (l : UInt32) (num : Nat) :
    ∀ (d pos off : Nat) (acc : ImageInfo), d = num - pos →
      OpcodeExtentRel p acc (parseOpcodeListGo p l num pos off acc) := by
  intro d
  induction d with
  | zero =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    split
    · exact fun op hop => Or.inl hop
    · exact absurd hd (by omega)
  | succ d ih =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    dsimp only
    split
    · exact fun op hop => Or.inl hop
    · split
      · exact fun op hop => Or.inl hop
      · split
        · exact fun op hop => Or.inl hop
        · rename_i hguard
          let newOp : Opcode :=
            { list := l, id := decU32 true p off, version := decU32 true p (off + 4),
              flags := decU32 true p (off + 8),
              params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) }
          have hb : off + 16 + (decU32 true p (off + 12)).toNat ≤ p.size := by
            have h2 : ¬ off + 16 + (decU32 true p (off + 12)).toNat > p.size := by
              intro hc
              exact hguard (by simp [hc])
            omega
          have hnew : newOp.params.size ≤ p.size := by
            dsimp only [newOp]
            rw [ByteArray.size_extract, Nat.min_eq_left hb, Nat.add_sub_cancel_left]
            omega
          have hstep : OpcodeExtentRel p acc
              (applyOpcodeExtra p l (decU32 true p off) (off + 16)
                (decU32 true p (off + 12)).toNat (pushOpcode acc newOp)) := by
            intro o ho
            rw [applyOpcodeExtra_opcodes] at ho
            exact opcodeExtentRel_push p acc newOp hnew o ho
          exact opcodeExtentRel_trans hstep
            (ih (pos + 1) (off + 16 + (decU32 true p (off + 12)).toNat)
              (applyOpcodeExtra p l (decU32 true p off) (off + 16)
                (decU32 true p (off + 12)).toNat (pushOpcode acc newOp)) (by omega))

/-- A parsed opcode list only appends opcodes whose params lie inside the
payload (pre-existing opcodes are untouched). -/
theorem parseOpcodeList_extent (l : UInt32) (p : ByteArray) (img : ImageInfo) :
    ∀ op ∈ (parseOpcodeList l p img).raw.opcodes,
      op ∈ img.raw.opcodes ∨ op.params.size ≤ p.size := by
  unfold parseOpcodeList
  dsimp only
  split
  · exact fun op hop => Or.inl hop
  · split
    · exact fun op hop => Or.inl hop
    · exact go_extent p l (decU32 true p 0).toNat (decU32 true p 0).toNat 0 4 img rfl

/-- Opcodes parsed into an empty image all fit inside the payload. -/
theorem parseOpcodeList_extent_empty (l : UInt32) (p : ByteArray) :
    ∀ op ∈ (parseOpcodeList l p {}).raw.opcodes, op.params.size ≤ p.size := by
  intro op hop
  rcases parseOpcodeList_extent l p {} op hop with h | h
  · nomatch h
  · exact h

/-! ## Opcode content invariants (P3.6) -/

/-- Every gainmap/warp/vignette stored in an image is well formed:
gainmaps have exactly `pixelCount * 4` pixel bytes and stay under the item
cap; warps have ≤ 4 planes, 24 coefficients and 2 centre values; vignettes
have 5 radial terms and 2 centre values. -/
structure OpcodeOk (img : ImageInfo) : Prop where
  gainmaps : ∀ gm ∈ img.raw.gainmaps,
    gm.pixelCount ≤ maxGainmapItems ∧ gm.pixels.size = gm.pixelCount * 4
  warps : ∀ w ∈ img.raw.warps,
    w.planeCount.toNat ≤ 4 ∧ w.coeff.size = 24 ∧ w.center.size = 2
  vignettes : ∀ v ∈ img.raw.vignettes,
    v.k.size = 5 ∧ v.center.size = 2

theorem opcodeOk_default : OpcodeOk ({} : ImageInfo) where
  gainmaps := by simp
  warps := by simp
  vignettes := by simp

/-- `pushOpcode` only touches the opcode array, which `OpcodeOk` ignores. -/
theorem opcodeOk_pushOpcode (acc : ImageInfo) (op : Opcode) (hin : OpcodeOk acc) :
    OpcodeOk (pushOpcode acc op) := by
  obtain ⟨hg, hw, hv⟩ := hin
  dsimp only [pushOpcode]
  exact ⟨hg, hw, hv⟩

theorem opcodeOk_push_gainmap {img : ImageInfo} (h : OpcodeOk img) {gm : Gainmap}
    (hgm : gm.pixelCount ≤ maxGainmapItems ∧ gm.pixels.size = gm.pixelCount * 4) :
    OpcodeOk { img with raw := { img.raw with gainmaps := img.raw.gainmaps.push gm } } where
  gainmaps := by
    intro g hg
    simp only [Array.mem_push] at hg
    rcases hg with hg | rfl
    · exact h.gainmaps g hg
    · exact hgm
  warps := h.warps
  vignettes := h.vignettes

theorem opcodeOk_push_warp {img : ImageInfo} (h : OpcodeOk img) {w : Warp}
    (hw : w.planeCount.toNat ≤ 4 ∧ w.coeff.size = 24 ∧ w.center.size = 2) :
    OpcodeOk { img with raw := { img.raw with warps := img.raw.warps.push w } } where
  gainmaps := h.gainmaps
  warps := by
    intro x hx
    simp only [Array.mem_push] at hx
    rcases hx with hx | rfl
    · exact h.warps x hx
    · exact hw
  vignettes := h.vignettes

theorem opcodeOk_push_vignette {img : ImageInfo} (h : OpcodeOk img) {v : Vignette}
    (hv : v.k.size = 5 ∧ v.center.size = 2) :
    OpcodeOk { img with raw := { img.raw with vignettes := img.raw.vignettes.push v } } where
  gainmaps := h.gainmaps
  warps := h.warps
  vignettes := by
    intro x hx
    simp only [Array.mem_push] at hx
    rcases hx with hx | rfl
    · exact h.vignettes x hx
    · exact hv

/-- A warp's plane count, stored as `UInt32`, stays ≤ 4 when the source count does. -/
theorem planeCount_toNat_le (n : Nat) (h : n ≤ 4) : (n.toUInt32).toNat ≤ 4 := by
  have h2 : (n.toUInt32).toNat = n % 2 ^ 32 := by simp
  have := Nat.mod_le n (2 ^ 32)
  omega

/-- `applyOpcodeExtra` preserves the content bundle.  `hfit` is the enclosing
opcode-list guard `off + nbytes ≤ p.size`; it is what makes the gainmap pixel
extract have exactly `numItems * 4` bytes. -/
theorem applyOpcodeExtra_preserves_opcodeOk (p : ByteArray) (l : UInt32) (id : UInt32)
    (off nbytes : Nat) (hfit : off + nbytes ≤ p.size) (acc : ImageInfo)
    (hin : OpcodeOk acc) :
    OpcodeOk (applyOpcodeExtra p l id off nbytes acc) := by
  unfold applyOpcodeExtra
  dsimp only
  split
  · split
    · apply opcodeOk_push_warp hin
      exact ⟨planeCount_toNat_le _ (by omega), mergeFixed_size _ _ _ _, by simp⟩
    · exact hin
  · split
    · split
      · apply opcodeOk_push_vignette hin
        exact ⟨by simp, by simp⟩
      · exact hin
    · split
      · split
        · split
          · rename_i hgain
            apply opcodeOk_push_gainmap hin
            constructor
            · exact hgain.2.1
            · rw [ByteArray.size_extract, Nat.min_eq_left, Nat.add_sub_cancel_left]
              omega
          · exact hin
        · exact hin
      · exact hin

/-- The opcode worker preserves the content bundle. -/
theorem go_opcodeOk (p : ByteArray) (l : UInt32) (num : Nat) :
    ∀ (d pos off : Nat) (acc : ImageInfo), d = num - pos → OpcodeOk acc →
      OpcodeOk (parseOpcodeListGo p l num pos off acc) := by
  intro d
  induction d with
  | zero =>
    intro pos off acc hd hin
    unfold parseOpcodeListGo
    split
    · exact hin
    · exact absurd hd (by omega)
  | succ d ih =>
    intro pos off acc hd hin
    unfold parseOpcodeListGo
    dsimp only
    split
    · exact hin
    · split
      · exact hin
      · split
        · exact hin
        · rename_i hguard
          have hb : off + 16 + (decU32 true p (off + 12)).toNat ≤ p.size := by
            have h2 : ¬ off + 16 + (decU32 true p (off + 12)).toNat > p.size := by
              intro hc
              exact hguard (by simp [hc])
            omega
          exact ih (pos + 1) (off + 16 + (decU32 true p (off + 12)).toNat)
            (applyOpcodeExtra p l (decU32 true p off) (off + 16)
              (decU32 true p (off + 12)).toNat
              (pushOpcode acc
                { list := l, id := decU32 true p off, version := decU32 true p (off + 4),
                  flags := decU32 true p (off + 8),
                  params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) }))
            (by omega)
            (applyOpcodeExtra_preserves_opcodeOk p l _ _ _ hb _
              (opcodeOk_pushOpcode acc _ hin))

theorem parseOpcodeList_preserves_opcodeOk (l : UInt32) (p : ByteArray) (img : ImageInfo)
    (hin : OpcodeOk img) : OpcodeOk (parseOpcodeList l p img) := by
  unfold parseOpcodeList
  dsimp only
  split
  · exact hin
  · split
    · exact hin
    · exact go_opcodeOk p l (decU32 true p 0).toNat (decU32 true p 0).toNat 0 4 img rfl hin

/-- Applying any DNG metadata tag preserves the fixed-capacity bundle: every
fixed array is written through `mergeFixed`/`pad` (which yield exactly their
capacity), and all other tags leave `cfa`/`raw` untouched. -/
theorem applyDngTag_preserves_metaOk {doc : Document} {ifdIndex : UInt32}
    {img out : ImageInfo} {e : Entry}
    (h : applyDngTag doc ifdIndex img e = .ok out) (hin : MetaOk img) :
    MetaOk out := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17⟩ := hin
  unfold applyDngTag at h
  split at h
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try (dsimp only at h; split at h))
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  all_goals (first
    | (simp only [mergeFixed_size, pad_size, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        h10, h11, h12, h13, h14, h15, h16, h17])
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).cfa_pattern)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).cfa_planeColor)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_blackLevel)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_whiteLevel)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_colorMatrix1)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_colorMatrix2)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_forwardMatrix1)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_forwardMatrix2)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_cameraCalibration1)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_cameraCalibration2)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_analogBalance)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_asShotNeutral)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_dngVersion)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_activeArea)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_profileToneCurve)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_noiseProfile)
    | (exact (parseOpcodeList_preserves_metaOk _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).raw_cr2Slices))

/-- `parseExifInto` preserves the fixed-capacity bundle: its entry loop skips
zero-size entries and otherwise applies `applyDngTag`, which preserves `MetaOk`. -/
theorem parseExifInto_preserves_metaOk {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {img out : ImageInfo} (h : parseExifInto doc off ifdIndex img = .ok out)
    (hin : MetaOk img) : MetaOk out := by
  unfold parseExifInto at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (rename_i hloop)
  all_goals (refine forIn_except_preserves (List.range _) _ MetaOk ?_ ?_ img hin out hloop)
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        first | (cases hstep; exact hb) | (cases hstep)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          first | (cases hstep; exact applyDngTag_preserves_metaOk ho hb) | (cases hstep)

set_option backward.split false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
/-- `applyEntry` preserves the fixed-capacity bundle: every structural tag only
writes scalar fields (leaving `cfa`/`raw` untouched), and the fallback tag goes
through `applyDngTag_preserves_metaOk`. -/
theorem applyEntry_preserves_metaOk {doc : Document} {ifdIndex : UInt32}
    {st st' : ParsedIFD} {e : Entry}
    (h : applyEntry doc ifdIndex st e = .ok st') (hin : MetaOk st.image) :
    MetaOk st'.image := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hin
  unfold applyEntry at h
  split at h
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [bind, Except.bind] at h; split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (dsimp only []))
  all_goals (try (exact applyDngTag_preserves_metaOk (by assumption) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17⟩))
  all_goals (try (exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩))
  all_goals (try (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
  all_goals (simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17])

set_option backward.split false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
/-- A `parseIFD` result keeps the SubIFD count at most `4096`; since `parseIFD`
starts from `{}` (`subIFDs = #[]`), the bound holds unconditionally. -/
theorem parseIFD_subIFDs_size_le {doc : Document} {off : Nat} {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) : st.subIFDs.size ≤ 4096 := by
  unfold parseIFD parseIFDEntries at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (dsimp only []))
  all_goals (refine forIn_except_preserves (List.range _) _ (fun s : ParsedIFD => s.subIFDs.size ≤ 4096) ?_ ?_ ({} : ParsedIFD) (by simp) _ (by assumption))
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        first | (cases hstep; exact hb) | (cases hstep)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          first | (cases hstep; exact applyEntry_subIFDs_size_le ho hb) | (cases hstep)

set_option backward.split false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
/-- A `parseIFD` result's `exifIfdOffset`, when present, is a valid file offset
(the EXIF IFD was parsed successfully). -/
theorem parseIFD_exifOffset_lt {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {st : ParsedIFD} {exifOff : Nat}
    (h : parseIFD doc off ifdIndex = .ok st) (he : st.exifIfdOffset = some exifOff) :
    exifOff < doc.data.size := by
  unfold parseIFD parseIFDEntries at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (dsimp only [] at he))
  all_goals (try (simp_all only [Option.some.injEq]))
  all_goals (try (exact parseExifInto_off_lt (by assumption)))
  all_goals (try (exact parseExifInto_off_lt (by simp_all)))
  all_goals (try (exfalso; simp_all))

/-! ## Opcode-list parser (P3.6) -/

/-- A too-short opcode-list payload is left unparsed. -/
theorem parseOpcodeList_short (l : UInt32) (p : ByteArray) (img : ImageInfo)
    (h : p.size < 4) : parseOpcodeList l p img = img := by
  unfold parseOpcodeList; simp only [h, if_true]

/-- An opcode list declaring more than `maxOpcodes` opcodes is skipped. -/
theorem parseOpcodeList_toomany (l : UInt32) (p : ByteArray) (img : ImageInfo)
    (h : ¬ p.size < 4) (h2 : (decU32 true p 0).toNat > maxOpcodes) :
    parseOpcodeList l p img = img := by
  unfold parseOpcodeList; simp only [h, if_false, h2, if_true]

/-- `MetaOk` transfers across image infos agreeing on `cfa` and `raw`. -/
theorem metaOk_congr {a b : ImageInfo} (ha : MetaOk a) (hcf : b.cfa = a.cfa)
    (hrw : b.raw = a.raw) : MetaOk b := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := ha
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [hcf, hrw, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]

/-- `buildSegments`'s tail only writes `bitsPerSampleDecoded`, `segments` and
`jpegByteCount`, so the fixed-capacity bundle survives it. -/
theorem metaOk_setSegs {a : ImageInfo} (h : MetaOk a) (bps : UInt16)
    (segs : Array Segment) (jbc : UInt64) :
    MetaOk { a with bitsPerSampleDecoded := bps, segments := segs, jpegByteCount := jbc } :=
  metaOk_congr h rfl rfl

/-- Transport the `MetaOk` invariant across a `forIn` loop. -/
theorem forIn_metaOk_gen {n : Nat} {f : Nat → ParsedIFD → Except Error (ForInStep ParsedIFD)}
    {init out : ParsedIFD}
    (h : forIn (List.range n) init f = .ok out) (hin : MetaOk init.image)
    (hy : ∀ i s t, f i s = .ok (.yield t) → MetaOk s.image → MetaOk t.image)
    (hd : ∀ i s t, f i s = .ok (.done t) → MetaOk s.image → MetaOk t.image) :
    MetaOk out.image :=
  forIn_except_preserves (List.range n) f (fun s : ParsedIFD => MetaOk s.image) hy hd init hin out h

set_option backward.split false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
/-- A `parseIFD` result's image satisfies the fixed-capacity bundle (its entry
loop preserves `MetaOk` from `{}`, and the exif/segment tail reuses it). -/
theorem parseIFD_metaOk {doc : Document} {off : Nat} {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) : MetaOk st.image := by
  unfold parseIFD parseIFDEntries at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (dsimp only []))
  all_goals (first
    | (refine metaOk_setSegs ?_ ?_ ?_ ?_
       first | (refine parseExifInto_preserves_metaOk (by assumption) ?_) | skip
       refine forIn_metaOk_gen (by assumption) metaOk_default ?_ ?_)
    | (first | (refine parseExifInto_preserves_metaOk (by assumption) ?_) | skip
       refine forIn_metaOk_gen (by assumption) metaOk_default ?_ ?_))
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        first | (cases hstep; exact hb) | (cases hstep)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          first | (cases hstep; exact applyEntry_preserves_metaOk ho hb) | (cases hstep)


theorem applyOpcodeExtra_segments (p : ByteArray) (l : UInt32) (id : UInt32)
    (off nbytes : Nat) (acc : ImageInfo) :
    (applyOpcodeExtra p l id off nbytes acc).segments = acc.segments := by
  unfold applyOpcodeExtra
  dsimp only
  repeat (first | split | rfl)

theorem go_segments (p : ByteArray) (l : UInt32) (num : Nat) :
    ∀ (d pos off : Nat) (acc : ImageInfo), d = num - pos →
      (parseOpcodeListGo p l num pos off acc).segments = acc.segments := by
  intro d
  induction d with
  | zero =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    split
    · rfl
    · exact absurd hd (by omega)
  | succ d ih =>
    intro pos off acc hd
    unfold parseOpcodeListGo
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · have hrec := ih (pos + 1) (off + 16 + (decU32 true p (off + 12)).toNat)
              (applyOpcodeExtra p l (decU32 true p off) (off + 16) (decU32 true p (off + 12)).toNat ({ acc with raw := { acc.raw with opcodes := acc.raw.opcodes.push { list := l, id := decU32 true p off, version := decU32 true p (off + 4), flags := decU32 true p (off + 8), params := p.extract (off + 16) (off + 16 + (decU32 true p (off + 12)).toNat) } } })) (by omega)
          rw [applyOpcodeExtra_segments] at hrec
          exact hrec

theorem parseOpcodeList_segments (l : UInt32) (p : ByteArray) (img : ImageInfo) :
    (parseOpcodeList l p img).segments = img.segments := by
  unfold parseOpcodeList
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact go_segments p l (decU32 true p 0).toNat (decU32 true p 0).toNat 0 4 img rfl

/-! ## Segment preservation helpers (P3.4) -/


/-- `applyDngTag` never touches `image.segments`. -/
theorem applyDngTag_segments {doc : Document} {ifdIndex : UInt32} {img out : ImageInfo} {e : Entry}
    (h : applyDngTag doc ifdIndex img e = .ok out) : out.segments = img.segments := by
  unfold applyDngTag at h
  all_goals (try (exact parseOpcodeList_segments _ _ _))
  all_goals (try (split at h))
  all_goals (try (dsimp only at h))
  all_goals (try (split at h))
  all_goals (try (dsimp only at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try rfl)
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (exact parseOpcodeList_segments _ _ _))
  all_goals (try rfl)

/-- `applyEntry` never touches `image.segments`. -/
theorem applyEntry_segments {doc : Document} {ifdIndex : UInt32} {st st' : ParsedIFD} {e : Entry}
    (h : applyEntry doc ifdIndex st e = .ok st') :
    st'.image.segments = st.image.segments := by
  unfold applyEntry at h
  split at h
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [bind, Except.bind] at h; split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (dsimp only []))
  all_goals (try rfl)
  all_goals (try (exact applyDngTag_segments (by assumption)))

/-- `parseExifInto` never touches `image.segments` (its entry loop applies
`applyDngTag`, which preserves segments). -/
theorem parseExifInto_segments {doc : Document} {off : Nat} {ifdIndex : UInt32} {img out : ImageInfo}
    (h : parseExifInto doc off ifdIndex img = .ok out) : out.segments = img.segments := by
  unfold parseExifInto at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (refine forIn_except_preserves (List.range _) _ (fun s : ImageInfo => s.segments = img.segments) ?_ ?_ img rfl _ (by assumption))
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        try (cases hstep)
        try (exact hb)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          try (cases hstep)
          try (rw [applyDngTag_segments ho, hb])

/-- A `forIn` loop starting from `{}` whose steps preserve `image.segments`
leaves `image.segments = #[]`. -/
theorem loop_from_nil_segments_nil {n : Nat}
    {f : Nat → ParsedIFD → Except Error (ForInStep ParsedIFD)}
    {out : ParsedIFD} (h : forIn (List.range n) ({} : ParsedIFD) f = .ok out)
    (hy : ∀ i s t, f i s = .ok (.yield t) → t.image.segments = s.image.segments)
    (hd : ∀ i s t, f i s = .ok (.done t) → t.image.segments = s.image.segments) :
    out.image.segments = #[] := by
  have hc : out.image.segments = ({} : ParsedIFD).image.segments :=
    forIn_except_preserves (List.range n) f
      (fun s : ParsedIFD => s.image.segments = ({} : ParsedIFD).image.segments)
      (by intro i s t hs hb; rw [hy i s t hs, hb])
      (by intro i s t hs hb; rw [hd i s t hs, hb]) _ rfl out h
  simpa using hc

/-! ## Document-traversal helper lemmas (P3.5) -/

/-- `enqueue` only changes `queue`, so `images` is unchanged. -/
theorem enqueue_images (s : DocState) (off depth : Nat) : (enqueue s off depth).images = s.images := rfl

/-- A `foldl` of `enqueue` steps (guarded or not) leaves `images` unchanged. -/
theorem foldl_enqueue_images (soffs : List Nat) (s : DocState) (g : DocState → Nat) :
    (soffs.foldl (fun s soff => if s.queue.size < (1 <<< 20) then enqueue s soff (g s) else s) s).images
      = s.images := by
  induction soffs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih, enqueue_images]
    · rw [ih]

/-! ## `parseIFD` entry-loop step preserves `image.segments` -/

/-- One `parseIFD` entry-loop step (in its `let pos` desugared form) preserves
`image.segments` on a `.yield`. -/
theorem step_segments {doc : Document} {ifdIndex : UInt32} {entriesStart stride inlineCap i : Nat}
    {a b : ParsedIFD}
    (hs2 : (let pos := entriesStart + i * stride
            (match parseEntryRow doc pos stride inlineCap
              { data := doc.data, pos := pos,
                endian := if doc.bigEndian = true then Endian.big else Endian.little } with
            | Except.error err => Except.error err
            | Except.ok e =>
              if e.typeSize = 0 then pure (ForInStep.yield a)
              else match applyEntry doc ifdIndex a e with
                | Except.error err => Except.error err
                | Except.ok o => pure (ForInStep.yield o))) = .ok (ForInStep.yield b)) :
    b.image.segments = a.image.segments := by
  simp only [] at hs2
  split at hs2
  · cases hs2
  · rename_i e _
    split at hs2
    · simp only [pure, Except.pure, Except.ok.injEq] at hs2
      obtain rfl := ForInStep.yield.inj hs2; rfl
    · split at hs2
      · cases hs2
      · rename_i o ho
        simp only [pure, Except.pure, Except.ok.injEq] at hs2
        obtain rfl := ForInStep.yield.inj hs2
        rw [applyEntry_segments ho]

/-- The `parseIFD` entry loop, stated with the concrete entry-table geometry
(`cs` = count-size, `stride`, `ic` = inline capacity — the bigtiff-selected
constants), started from `{}`, leaves `image.segments = #[]`. -/
theorem parseIFD_loop_segments_nil (doc : Document) (ifdIndex : UInt32) (off cs stride ic n : Nat) :
    ∀ (out : ParsedIFD),
      forIn (List.range n) ({} : ParsedIFD) (fun i (__s : ParsedIFD) =>
        match parseEntryRow doc (off + cs + i * stride) stride ic
          { data := doc.data, pos := off + cs + i * stride,
            endian := if doc.bigEndian = true then Endian.big else Endian.little } with
        | Except.error err => Except.error err
        | Except.ok e =>
          if e.typeSize = 0 then pure (ForInStep.yield __s)
          else match applyEntry doc ifdIndex __s e with
            | Except.error err => Except.error err
            | Except.ok o => pure (ForInStep.yield o)) = .ok out →
      out.image.segments = #[] := by
  intro out h
  refine loop_from_nil_segments_nil h ?_ ?_
  · intro i a b hs2
    split at hs2
    · cases hs2
    · rename_i e _
      split at hs2
      · simp only [pure, Except.pure, Except.ok.injEq] at hs2
        obtain rfl := ForInStep.yield.inj hs2; rfl
      · split at hs2
        · cases hs2
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hs2
          obtain rfl := ForInStep.yield.inj hs2
          rw [applyEntry_segments ho]
  · intro i a b hs2
    split at hs2
    · cases hs2
    · rename_i e _
      split at hs2
      · simp only [pure, Except.pure, Except.ok.injEq] at hs2; cases hs2
      · split at hs2
        · cases hs2
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hs2; cases hs2

/-- The hoisted `parseIFDEntries` loop, started from `{}`, leaves
`image.segments = #[]` (named-function form of the `parseIFD` entry loop). -/
theorem parseIFDEntries_segments_nil (doc : Document) (ifdIndex : UInt32)
    {es stride ic n : Nat} {out : ParsedIFD}
    (h : parseIFDEntries doc ifdIndex es stride ic n {} = .ok out) :
    out.image.segments = #[] := by
  unfold parseIFDEntries at h
  refine loop_from_nil_segments_nil h ?_ ?_
  · intro i a b hs2
    simp only [bind, Except.bind, pure, Except.pure] at hs2
    split at hs2
    · cases hs2
    · rename_i e he
      split at hs2
      · simp only [Except.ok.injEq] at hs2
        obtain rfl := ForInStep.yield.inj hs2; rfl
      · split at hs2
        · cases hs2
        · rename_i o ho
          simp only [Except.ok.injEq] at hs2
          obtain rfl := ForInStep.yield.inj hs2
          rw [applyEntry_segments ho]
  · intro i a b hs2
    simp only [bind, Except.bind, pure, Except.pure] at hs2
    split at hs2 <;> (try (split at hs2)) <;> (try (split at hs2)) <;> cases hs2

set_option maxHeartbeats 1000000
attribute [local irreducible] parseIFDEntries

/-! ## `parseIFD` segments bounds (P3.4) -/

/-- Every segment produced by `parseIFD` lies within the file: the entry loop
(or EXIF sub-parse) never sets `segments`, and the only writer is a successful
`buildSegments`, whose result is bounded by `buildSegments_bounds`. -/
theorem parseIFD_segments_bounds {doc : Document} {off : Nat} {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) :
    ∀ s ∈ st.image.segments, SegmentBound doc s := by
  unfold parseIFD at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (dsimp only []))
  all_goals (try (exact buildSegments_bounds (by assumption)))
  all_goals (try (intro s hs))
  all_goals (try (rw [parseExifInto_segments (by assumption)] at hs))
  all_goals (rename_i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10)
  all_goals (first
    | rw [parseIFDEntries_segments_nil doc ifdIndex i1] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i2] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i3] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i4] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i5] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i6] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i7] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i8] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i9] at hs
    | rw [parseIFDEntries_segments_nil doc ifdIndex i10] at hs)
  all_goals (simp at hs)

/-- `enqueueSubIFDs` leaves `images`, `visited` and `ifdSeq` untouched
(queue-only mutations). -/
theorem enqueueSubIFDs_fields (s : DocState) (depth : Nat) (subIFDs : Array Nat) :
    (enqueueSubIFDs s depth subIFDs).images = s.images ∧
    (enqueueSubIFDs s depth subIFDs).visited = s.visited ∧
    (enqueueSubIFDs s depth subIFDs).ifdSeq = s.ifdSeq := by
  unfold enqueueSubIFDs
  rw [← Array.foldl_toList]
  induction subIFDs.toList generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · exact (ih (if s.queue.size < 1 <<< 20 then enqueue s x (depth + 1) else s)).1.trans
        (by split <;> simp [enqueue])
    · exact (ih (if s.queue.size < 1 <<< 20 then enqueue s x (depth + 1) else s)).2.1.trans
        (by split <;> simp [enqueue])
    · exact (ih (if s.queue.size < 1 <<< 20 then enqueue s x (depth + 1) else s)).2.2.trans
        (by split <;> simp [enqueue])

/-- `enqueueSubIFDs` keeps the queue within the cap (given the input queue
is within it): each guarded enqueue grows the queue by one but stops at
the cap. -/
theorem enqueueSubIFDs_queue_le (s : DocState) (depth : Nat) (subIFDs : Array Nat)
    (hcap : s.queue.size ≤ 1 <<< 20) :
    (enqueueSubIFDs s depth subIFDs).queue.size ≤ 1 <<< 20 := by
  unfold enqueueSubIFDs
  rw [← Array.foldl_toList]
  induction subIFDs.toList generalizing s with
  | nil => exact hcap
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hlt
      have hcap' : (enqueue s x (depth + 1)).queue.size ≤ 1 <<< 20 := by
        simp only [enqueue, Array.size_push]
        have h20 : (1 <<< 20 : Nat) = 1048576 := by decide
        omega
      exact ih (enqueue s x (depth + 1)) hcap'
    · exact ih s hcap


set_option maxHeartbeats 1000000

/-- The `stepFinish` tail preserves the images cap (the push is guarded by
a `≥ 1024` throw). -/
theorem stepFinish_images_le {s s' : DocState} {depth : Nat} {st : ParsedIFD}
    (h : stepFinish s depth st = .ok (some s')) (hin : s.images.size ≤ 1024) :
    s'.images.size ≤ 1024 := by
  unfold stepFinish at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hwh : (st.hasWidth && st.hasHeight) = true
  · rw [if_pos hwh] at h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8] at h
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        by_cases hbig :
          (enqueue (enqueueSubIFDs s depth st.subIFDs) st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [Array.size_push] at *
          omega
      · rw [if_neg hn] at h
        by_cases hbig : (enqueueSubIFDs s depth st.subIFDs).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [Array.size_push] at *
          omega
    · rw [if_neg hd8] at h
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        by_cases hbig : (enqueue s st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [Array.size_push] at *
          omega
      · rw [if_neg hn] at h
        by_cases hbig : s.images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [Array.size_push] at *
          omega
  · rw [if_neg hwh] at h
    try (simp only [bind, Except.bind, pure, Except.pure] at h)
    simp only [Except.ok.injEq, Option.some.injEq] at h
    obtain rfl := h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8]
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn]
        rw [enqueue_images]
        simp only [enqueueSubIFDs_fields]
        exact hin
      · rw [if_neg hn]
        simp only [enqueueSubIFDs_fields]
        exact hin
    · rw [if_neg hd8]
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      · rw [if_pos hn]
        rw [enqueue_images]
        exact hin
      · rw [if_neg hn]
        exact hin

/-- The `stepFinish` tail keeps the queue within the cap (the enqueues are
guarded by the cap check). -/
theorem stepFinish_queue_le {s s' : DocState} {depth : Nat} {st : ParsedIFD}
    (h : stepFinish s depth st = .ok (some s')) (hcap : s.queue.size ≤ 1 <<< 20) :
    s'.queue.size ≤ 1 <<< 20 := by
  unfold stepFinish at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hwh : (st.hasWidth && st.hasHeight) = true
  · rw [if_pos hwh] at h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8] at h
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        have hg : (enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hn
          exact of_decide_eq_true hn.right
        by_cases hbig :
          (enqueue (enqueueSubIFDs s depth st.subIFDs) st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [enqueue, Array.size_push] at *
          omega
      · rw [if_neg hn] at h
        by_cases hbig : (enqueueSubIFDs s depth st.subIFDs).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          exact enqueueSubIFDs_queue_le _ _ _ hcap
    · rw [if_neg hd8] at h
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        have hg : s.queue.size < 1 <<< 20 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hn
          exact of_decide_eq_true hn.right
        by_cases hbig : (enqueue s st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp only [enqueue, Array.size_push] at *
          omega
      · rw [if_neg hn] at h
        by_cases hbig : s.images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          exact hcap
  · rw [if_neg hwh] at h
    try (simp only [bind, Except.bind, pure, Except.pure] at h)
    simp only [Except.ok.injEq, Option.some.injEq] at h
    obtain rfl := h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8]
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn]
        have hg : (enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hn
          exact of_decide_eq_true hn.right
        simp only [enqueue, Array.size_push] at *
        omega
      · rw [if_neg hn]
        exact enqueueSubIFDs_queue_le _ _ _ hcap
    · rw [if_neg hd8]
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      · rw [if_pos hn]
        have hg : s.queue.size < 1 <<< 20 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hn
          exact of_decide_eq_true hn.right
        simp only [enqueue, Array.size_push] at *
        omega
      · rw [if_neg hn]
        exact hcap

/-- The `stepFinish` tail does not touch `ifdSeq`. -/
theorem stepFinish_ifdSeq {s s' : DocState} {depth : Nat} {st : ParsedIFD}
    (h : stepFinish s depth st = .ok (some s')) :
    s'.ifdSeq = s.ifdSeq := by
  unfold stepFinish at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hwh : (st.hasWidth && st.hasHeight) = true
  · rw [if_pos hwh] at h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8] at h
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        by_cases hbig :
          (enqueue (enqueueSubIFDs s depth st.subIFDs) st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp [enqueue, enqueueSubIFDs_fields]
      · rw [if_neg hn] at h
        by_cases hbig : (enqueueSubIFDs s depth st.subIFDs).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp [enqueue, enqueueSubIFDs_fields]
    · rw [if_neg hd8] at h
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      · rw [if_pos hn] at h
        by_cases hbig : (enqueue s st.nextIFD depth).images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          simp [enqueue]
      · rw [if_neg hn] at h
        by_cases hbig : s.images.size ≥ 1024
        · rw [if_pos hbig] at h
          simp only [Nat.toUInt32_eq, reduceCtorEq] at h
        · rw [if_neg hbig] at h
          try (simp only [bind, Except.bind, pure, Except.pure] at h)
          simp only [Except.ok.injEq, Option.some.injEq] at h
          obtain rfl := h
          rfl
  · rw [if_neg hwh] at h
    try (simp only [bind, Except.bind, pure, Except.pure] at h)
    simp only [Except.ok.injEq, Option.some.injEq] at h
    obtain rfl := h
    by_cases hd8 : depth < 8
    · rw [if_pos hd8]
      by_cases hn : (st.nextIFD != 0 &&
          decide ((enqueueSubIFDs s depth st.subIFDs).queue.size < 1 <<< 20)) = true
      · rw [if_pos hn]
        simp [enqueue, enqueueSubIFDs_fields]
      · rw [if_neg hn]
        simp [enqueue, enqueueSubIFDs_fields]
    · rw [if_neg hd8]
      by_cases hn : (st.nextIFD != 0 && decide (s.queue.size < 1 <<< 20)) = true
      all_goals
        (first
          | (rw [if_pos hn]; simp [enqueue])
          | (split <;> simp [enqueue])
          | (rw [if_neg hn]; rfl)
          | (split <;> rfl)
          | rfl)

/-- `parseDocumentStep` keeps `images` within the 1024 cap. -/
theorem parseDocumentStep_images_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hin : s.images.size ≤ 1024) :
    s'.images.size ≤ 1024 := by
  unfold parseDocumentStep at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h))
  all_goals
    (first
      | (exact stepFinish_images_le h hin)
      | (rw [← h]; exact hin)
      | exact hin
      | skip)

/-- `parseDocumentStep` keeps `queue` within the cap. -/
theorem parseDocumentStep_queue_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hcap : s.queue.size ≤ 1 <<< 20) :
    s'.queue.size ≤ 1 <<< 20 := by
  unfold parseDocumentStep at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h))
  all_goals
    (first
      | (exact stepFinish_queue_le h
          (by
            simp only [Array.size_extract]
            omega))
      | (rw [← h]; simp only [Array.size_extract]; omega)
      | (simp only [Array.size_extract] at *; omega)
      | omega
      | skip)

/-- `parseDocumentStep` keeps `ifdSeq` within the 1024 cap. -/
theorem parseDocumentStep_ifdSeq_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hseq : s.ifdSeq ≤ 1024) :
    s'.ifdSeq ≤ 1024 := by
  unfold parseDocumentStep at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h))
  all_goals
    (first
      | (have h9 := stepFinish_ifdSeq h
         have h10 : s'.ifdSeq = s.ifdSeq + 1 := by rw [h9]
         omega)
      | (rw [← h]; exact hseq)
      | (simp only [Array.size_extract] at *; omega)
      | omega
      | skip)

/-- The document loop preserves the three traversal caps. -/
theorem parseDocumentLoop_invariants {base : Document} {fuel : Nat} {s s' : DocState}
    (h : parseDocumentLoop base fuel s = .ok s')
    (himg : s.images.size ≤ 1024) (hcap : s.queue.size ≤ 1 <<< 20)
    (hseq : s.ifdSeq ≤ 1024) :
    s'.images.size ≤ 1024 ∧ s'.queue.size ≤ 1 <<< 20 ∧ s'.ifdSeq ≤ 1024 := by
  induction fuel generalizing s with
  | zero =>
    unfold parseDocumentLoop at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      obtain rfl := h
      exact ⟨himg, hcap, hseq⟩
    · have h2 : (Except.error ({ status := .unsupported, stage := .ifd, message := "IFD traversal fuel exhausted" } : Error) : Except Error DocState) = Except.ok s' := h
      simp at h2
  | succ fuel ih =>
    unfold parseDocumentLoop at h
    try (simp only [bind, Except.bind, pure, Except.pure] at h)
    split at h
    · simp at h
    · rename_i r hstep
      cases r with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        obtain rfl := h
        exact ⟨himg, hcap, hseq⟩
      | some s₀ =>
        have hstep' : parseDocumentStep base s = .ok (some s₀) := by rw [hstep]
        exact ih h (parseDocumentStep_images_le hstep' himg)
          (parseDocumentStep_queue_le hstep' hcap)
          (parseDocumentStep_ifdSeq_le hstep' hseq)


/-! ## Document-level opcode content invariants (P3.6) -/



set_option backward.split false
set_option linter.unusedSimpArgs false

/-- `OpcodeOk` only depends on the gainmap/warp/vignette arrays. -/
theorem opcodeOk_of_eq {a b : ImageInfo} (h : OpcodeOk a)
    (hg : b.raw.gainmaps = a.raw.gainmaps) (hw : b.raw.warps = a.raw.warps)
    (hv : b.raw.vignettes = a.raw.vignettes) : OpcodeOk b where
  gainmaps := fun gm hgm => h.gainmaps gm (hg ▸ hgm)
  warps := fun x hx => h.warps x (hw ▸ hx)
  vignettes := fun x hx => h.vignettes x (hv ▸ hx)

theorem opcodeOk_setSegs {a : ImageInfo} (h : OpcodeOk a) (bps : UInt16)
    (segs : Array Segment) (jbc : UInt64) :
    OpcodeOk { a with bitsPerSampleDecoded := bps, segments := segs, jpegByteCount := jbc } :=
  opcodeOk_of_eq h rfl rfl rfl

theorem forIn_opcodeOk_gen {n : Nat} {f : Nat → ParsedIFD → Except Error (ForInStep ParsedIFD)}
    {init out : ParsedIFD}
    (h : forIn (List.range n) init f = .ok out) (hin : OpcodeOk init.image)
    (hy : ∀ i s t, f i s = .ok (.yield t) → OpcodeOk s.image → OpcodeOk t.image)
    (hd : ∀ i s t, f i s = .ok (.done t) → OpcodeOk s.image → OpcodeOk t.image) :
    OpcodeOk out.image :=
  forIn_except_preserves (List.range n) f (fun s : ParsedIFD => OpcodeOk s.image) hy hd init hin out h

/-- Applying any DNG metadata tag preserves the opcode content bundle: only the
three opcode-list tags touch gainmaps/warps/vignettes. -/
theorem applyDngTag_preserves_opcodeOk {doc : Document} {ifdIndex : UInt32}
    {img out : ImageInfo} {e : Entry}
    (h : applyDngTag doc ifdIndex img e = .ok out) (hin : OpcodeOk img) :
    OpcodeOk out := by
  obtain ⟨h1, h2, h3⟩ := hin
  unfold applyDngTag at h
  split at h
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try (dsimp only at h; split at h))
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (first
    | (exact opcodeOk_of_eq ⟨h1, h2, h3⟩ rfl rfl rfl)
    | (exact parseOpcodeList_preserves_opcodeOk _ _ _ ⟨h1, h2, h3⟩))

/-- `parseExifInto` preserves the opcode content bundle. -/
theorem parseExifInto_preserves_opcodeOk {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {img out : ImageInfo} (h : parseExifInto doc off ifdIndex img = .ok out)
    (hin : OpcodeOk img) : OpcodeOk out := by
  unfold parseExifInto at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (rename_i hloop)
  all_goals (refine forIn_except_preserves (List.range _) _ OpcodeOk ?_ ?_ img hin out hloop)
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        first | (cases hstep; exact hb) | (cases hstep)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          first | (cases hstep; exact applyDngTag_preserves_opcodeOk ho hb) | (cases hstep)

set_option maxHeartbeats 1000000
/-- `applyEntry` preserves the opcode content bundle. -/
theorem applyEntry_preserves_opcodeOk {doc : Document} {ifdIndex : UInt32}
    {st st' : ParsedIFD} {e : Entry}
    (h : applyEntry doc ifdIndex st e = .ok st') (hin : OpcodeOk st.image) :
    OpcodeOk st'.image := by
  obtain ⟨h1, h2, h3⟩ := hin
  unfold applyEntry at h
  split at h
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [bind, Except.bind] at h; split at h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (exfalso; cases h; done))
  all_goals (try (dsimp only []))
  all_goals (try (exact applyDngTag_preserves_opcodeOk (by assumption) ⟨h1, h2, h3⟩))
  all_goals (try (exact opcodeOk_of_eq ⟨h1, h2, h3⟩ rfl rfl rfl))

set_option maxHeartbeats 1000000
/-- A `parseIFD` result's image satisfies the opcode content bundle. -/
theorem parseIFD_opcodeOk {doc : Document} {off : Nat} {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) : OpcodeOk st.image := by
  unfold parseIFD parseIFDEntries at h
  dsimp only at h
  repeat (first
    | (split at h; all_goals (try (simp [throw, bind, Except.bind] at h)))
    | (simp only [bind, Except.bind, pure, Except.pure] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (cases h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (split at h))
  all_goals (try (simp [throw, bind, Except.bind] at h))
  all_goals (try (simp only [pure, Except.pure, Except.ok.injEq] at h))
  all_goals (try (subst h))
  all_goals (try (cases h))
  all_goals (try (dsimp only []))
  all_goals (first
    | (refine opcodeOk_setSegs ?_ ?_ ?_ ?_
       first | (refine parseExifInto_preserves_opcodeOk (by assumption) ?_) | skip
       refine forIn_opcodeOk_gen (by assumption) opcodeOk_default ?_ ?_)
    | (first | (refine parseExifInto_preserves_opcodeOk (by assumption) ?_) | skip
       refine forIn_opcodeOk_gen (by assumption) opcodeOk_default ?_ ?_))
  all_goals
    intro i s t hstep hb
    split at hstep
    · cases hstep
    · rename_i e _
      split at hstep
      · simp only [pure, Except.pure, Except.ok.injEq] at hstep
        first | (cases hstep; exact hb) | (cases hstep)
      · split at hstep
        · cases hstep
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at hstep
          first | (cases hstep; exact applyEntry_preserves_opcodeOk ho hb) | (cases hstep)

end Dng
