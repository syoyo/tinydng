import Dng.Document

namespace Dng

/-- Every queued `(offset, depth)` pair has depth at most `d`. -/
def QueueDepthLe (s : DocState) (d : Nat) : Prop :=
  ∀ p ∈ s.queue, p.2 ≤ d

theorem empty_queue_depthLe (d : Nat) : QueueDepthLe {} d := by
  intro p hp
  simp at hp

theorem enqueue_depthLe {s : DocState} {d off depth : Nat}
    (hs : QueueDepthLe s d) (hd : depth ≤ d) :
    QueueDepthLe (enqueue s off depth) d := by
  intro p hp
  simp only [enqueue, Array.mem_push] at hp
  rcases hp with hp | ⟨rfl, rfl⟩
  · exact hs p hp
  · exact hd

theorem enqueue_size_le {s : DocState} {off depth : Nat}
    (h : s.queue.size < 1 <<< 20) :
    (enqueue s off depth).queue.size ≤ 1 <<< 20 := by
  simp only [enqueue, Array.size_push]
  omega

theorem subIfd_depth_le {depth : Nat} (h : depth < 8) : depth + 1 ≤ 8 := by
  omega

theorem ifd_cap_succ {ifdSeq : Nat} (h : ifdSeq < 1024) : ifdSeq + 1 ≤ 1024 := by
  omega

theorem image_cap_succ {imageCount : Nat} (h : imageCount < 1024) :
    imageCount + 1 ≤ 1024 := by
  omega


/-! ## Step-function properties (P1.7 wiring) -/

theorem parseDocumentStep_queue_empty (base : Document) (s : DocState) (hs : s.queue.size = 0) :
    parseDocumentStep base s = .ok none := by
  unfold parseDocumentStep
  simp [hs]
  rfl

end Dng

