import Dng.Format

/-!
# Fixed-capacity metadata array invariants
-/

namespace Dng

/-- Padding/truncating a metadata array to a fixed capacity yields exactly
that capacity.  This is the invariant used for black/white levels, matrices,
tone curves, and noise profiles. -/
theorem pad_size (a : Array α) (n : Nat) (d : α) :
    (pad a n d).size = n := by
  unfold pad
  simp [Array.size_append, Array.size_extract, Array.size_replicate]
  omega


/-- Fixed capacities of the default DNG/CFA metadata structs. -/
theorem cfa_default_pattern_size : ({} : Cfa).pattern.size = 16 := rfl
theorem cfa_default_planeColor_size : ({} : Cfa).planeColor.size = 4 := rfl
theorem raw_default_blackLevel_size : ({} : RawInfo).blackLevel.size = 4 := rfl
theorem raw_default_whiteLevel_size : ({} : RawInfo).whiteLevel.size = 4 := rfl
theorem raw_default_colorMatrix1_size : ({} : RawInfo).colorMatrix1.size = 9 := rfl
theorem raw_default_forwardMatrix1_size : ({} : RawInfo).forwardMatrix1.size = 9 := rfl
theorem raw_default_profileToneCurve_size : ({} : RawInfo).profileToneCurve.size = 64 := rfl
theorem raw_default_noiseProfile_size : ({} : RawInfo).noiseProfile.size = 8 := rfl
theorem raw_default_dngVersion_size : ({} : RawInfo).dngVersion.size = 4 := rfl



/-- EXIF/segment/gainmap/opcode/warp/vignette metadata bounds. -/
theorem exif_orientation_lt_65536 (e : Exif) : e.orientation.toNat < 65536 :=
  UInt16.toNat_lt _

theorem segment_byteCount_lt_2_64 (s : Segment) : s.byteCount.toNat < 2 ^ 64 :=
  UInt64.toNat_lt _

theorem segment_width_lt_2_32 (s : Segment) : s.w.toNat < 2 ^ 32 :=
  UInt32.toNat_lt _

theorem gainmap_default_pixels_size : ({} : Gainmap).pixels.size = 0 := rfl
theorem opcode_default_params_size : ({} : Opcode).params.size = 0 := rfl
theorem warp_default_coeff_size : ({} : Warp).coeff.size = 24 := rfl
theorem warp_default_center_size : ({} : Warp).center.size = 2 := rfl
theorem vignette_default_k_size : ({} : Vignette).k.size = 5 := rfl
theorem vignette_default_center_size : ({} : Vignette).center.size = 2 := rfl


end Dng
