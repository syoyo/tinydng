import Dng.Geometry

/-!
# Reusable segment-push loop invariant

Core lemma for a successful-`buildSegments` bounds proof: a range loop that
only pushes pre-bounded segments preserves the all-segments-bounded
invariant.
-/

namespace Dng

def SegmentBound (doc : Document) (s : Segment) : Prop :=
  s.offset.toNat + s.byteCount.toNat ≤ doc.data.size

theorem forIn_except_preserves {α β : Type} (l : List α)
    (f : α → β → Except Error (ForInStep β)) (P : β → Prop)
    (hy : ∀ a b c, f a b = .ok (.yield c) → P b → P c)
    (hd : ∀ a b c, f a b = .ok (.done c) → P b → P c) :
    ∀ init, P init → ∀ r, forIn l init f = .ok r → P r := by
  induction l with
  | nil =>
    intro init h0 r h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact h0
  | cons a as ih =>
    intro init h0 r h
    rw [List.forIn_cons] at h
    cases hf : f a init with
    | error e => simp [hf, bind, Except.bind] at h
    | ok st =>
      cases st with
      | yield b =>
        simp [hf, bind, Except.bind] at h
        exact ih b (hy a init b hf h0) r h
      | done b =>
        simp [hf, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact hd a init b hf h0

theorem forIn_range_push_segment_bounded {doc : Document} {n : Nat}
    (f : Nat → Segment) (hf : ∀ i, SegmentBound doc (f i))
    (init r : Array Segment)
    (h : forIn (List.range n) init
      (fun i segs => (pure (ForInStep.yield (segs.push (f i))) :
        Except Error (ForInStep (Array Segment)))) = .ok r)
    (hinit : ∀ s ∈ init, SegmentBound doc s) :
    ∀ s ∈ r, SegmentBound doc s := by
  have hp := forIn_except_preserves (List.range n)
    (fun i segs => (pure (ForInStep.yield (segs.push (f i))) :
      Except Error (ForInStep (Array Segment))))
    (fun segs => ∀ s ∈ segs, SegmentBound doc s)
    (by
      intro i segs c hstep hP
      simp [pure, Except.pure] at hstep
      subst c
      intro s hs
      rw [Array.mem_push] at hs
      rcases hs with hs | rfl
      · exact hP s hs
      · exact hf i)
    (by
      intro i segs c hstep _
      simp [pure, Except.pure] at hstep)
    init hinit r h
  exact hp


theorem pushSegmentChecked_bounds {doc : Document} {ifdIndex : UInt32} {tag : UInt16}
    {segs segs' : Array Segment} {seg : Segment}
    (h : pushSegmentChecked doc ifdIndex tag segs seg = .ok segs')
    (hsegs : ∀ s ∈ segs, SegmentBound doc s) :
    ∀ s ∈ segs', SegmentBound doc s := by
  unfold pushSegmentChecked at h
  split at h
  · simp at h
  · rename_i hguard
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    intro s hs
    rw [Array.mem_push] at hs
    rcases hs with hs | rfl
    · exact hsegs s hs
    · unfold SegmentBound
      omega



theorem forIn_range_push_checked_bounded {doc : Document} {n : Nat}
    {ifdIndex : UInt32} {tag : UInt16} (f : Nat → Segment)
    (init r : Array Segment)
    (h : forIn (List.range n) init
      (fun i segs => pushSegmentChecked doc ifdIndex tag segs (f i) >>= fun segs' =>
        pure (ForInStep.yield segs')) = .ok r)
    (hinit : ∀ s ∈ init, SegmentBound doc s) :
    ∀ s ∈ r, SegmentBound doc s := by
  have hp := forIn_except_preserves (List.range n)
    (fun i segs => pushSegmentChecked doc ifdIndex tag segs (f i) >>= fun segs' =>
      pure (ForInStep.yield segs'))
    (fun segs => ∀ s ∈ segs, SegmentBound doc s)
    (by
      intro i b c hstep hP
      simp only [bind, Except.bind] at hstep
      cases hpush : pushSegmentChecked doc ifdIndex tag b (f i) with
      | error e => simp [hpush] at hstep
      | ok b1 =>
        simp only [hpush, pure, Except.pure, Except.ok.injEq,
          ForInStep.yield.injEq] at hstep
        subst c
        exact pushSegmentChecked_bounds hpush hP)
    (by
      intro i b c hstep _
      simp only [bind, Except.bind] at hstep
      cases hpush : pushSegmentChecked doc ifdIndex tag b (f i) with
      | error e => simp [hpush] at hstep
      | ok b1 => simp [hpush, pure, Except.pure] at hstep)
    init hinit r h
  exact hp











theorem buildTileSegments_bounds {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {w hh spp : Nat} {planar : UInt16} {segs : Array Segment}
    (h : buildTileSegments doc ifdIndex st img w hh spp planar = .ok segs) :
    ∀ s ∈ segs, SegmentBound doc s := by
  unfold buildTileSegments at h
  dsimp only at h
  let f : Nat → Segment := fun i =>
    tileSegment st img w hh (img.tileWidth.toNat) (img.tileLength.toNat)
      (ceilDivU64 w (img.tileWidth.toNat))
      (ceilDivU64 w (img.tileWidth.toNat) * ceilDivU64 hh (img.tileLength.toNat)) i
  exact forIn_range_push_checked_bounded f #[] segs h (by intro s hs; simp at hs)

theorem buildStripSegments_bounds {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {hh rows spp : Nat} {planar : UInt16} {segs : Array Segment}
    (h : buildStripSegments doc ifdIndex st img hh rows spp planar = .ok segs) :
    ∀ s ∈ segs, SegmentBound doc s := by
  unfold buildStripSegments at h
  dsimp only at h
  let f : Nat → Segment := fun i =>
    stripSegment st img hh rows (ceilDivU64 hh rows) i
  exact forIn_range_push_checked_bounded f #[] segs h (by intro s hs; simp at hs)







theorem buildSegmentsDispatch_bounds {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {w hh spp : Nat} {planar : UInt16} {segs : Array Segment}
    (h : buildSegmentsDispatch doc ifdIndex st img w hh spp planar = .ok segs) :
    ∀ s ∈ segs, SegmentBound doc s := by
  unfold buildSegmentsDispatch at h
  dsimp only at h
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (exact buildTileSegments_bounds h))
  all_goals (try (exact buildStripSegments_bounds h))
  all_goals (try (exact pushSegmentChecked_bounds h (by intro s hs; simp at hs)))

theorem buildSegments_bounds {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {segs : Array Segment}
    (h : buildSegments doc ifdIndex st = .ok segs) :
    ∀ s ∈ segs, SegmentBound doc s := by
  unfold buildSegments at h
  dsimp only at h
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (split at h))
  all_goals (try (exfalso; cases h))
  all_goals (try (exact buildSegmentsDispatch_bounds h))


end Dng
