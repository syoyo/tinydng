import Dng.Tiff
import Dng.Proofs.Reader

/-!
# Fast-format-check soundness
-/

namespace Dng

/-- If the quick DNG/TIFF format check accepts a buffer, it is at least four
bytes long.  This is the refinement bridge between the fast path
(`isDngHeader`) and the checked header parser. -/
theorem isDngHeader_true_size_ge_four {data : ByteArray}
    (h : isDngHeader data = true) : 4 ≤ data.size := by
  by_cases hlt : data.size < 4
  · have hfalse := isDngHeader_false_of_small hlt
    simp [h] at hfalse
  · omega


/-- A successful checked header parse consumes at least a TIFF header. -/
theorem parseHeader_success_size_ge_eight {data : ByteArray} {hdr : Header}
    (h : parseHeader data = .ok hdr) : 8 ≤ data.size := by
  by_cases hs : data.size < 8
  · obtain ⟨e, he, _, _⟩ := parseHeader_rejects_small hs
    simp [h] at he
  · omega


end Dng
