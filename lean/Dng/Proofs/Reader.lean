import Dng.Basic
import Dng.Tiff

/-!
# Reader / header consistency

Small P1 additions: endianness decoder shape lemmas and header/signature
consistency facts used by the parser/model review.
-/

namespace Dng

namespace Reader

/-- The endian-selected 16-bit decoder is explicit. -/
theorem readU16_endian (r : Reader) (b : ByteArray) :
    u16From r b = match r.endian with
      | .little => (b.get! 0).toUInt16 ||| ((b.get! 1).toUInt16 <<< 8)
      | .big => ((b.get! 0).toUInt16 <<< 8) ||| (b.get! 1).toUInt16 := by
  unfold u16From
  cases r.endian <;> rfl

/-- The endian-selected 32-bit decoder is explicit. -/
theorem readU32_endian (r : Reader) (b : ByteArray) :
    u32From r b = match r.endian with
      | .little => (b.get! 0).toUInt32 ||| ((b.get! 1).toUInt32 <<< 8) |||
          ((b.get! 2).toUInt32 <<< 16) ||| ((b.get! 3).toUInt32 <<< 24)
      | .big => ((b.get! 0).toUInt32 <<< 24) ||| ((b.get! 1).toUInt32 <<< 16) |||
          ((b.get! 2).toUInt32 <<< 8) ||| (b.get! 3).toUInt32 := by
  unfold u32From
  cases r.endian <;> rfl

/-- The endian-selected 64-bit decoder is explicit. -/
theorem readU64_endian (r : Reader) (b : ByteArray) :
    u64From r b = match r.endian with
      | .little =>
          (b.get! 0).toUInt64 ||| ((b.get! 1).toUInt64 <<< 8) |||
          ((b.get! 2).toUInt64 <<< 16) ||| ((b.get! 3).toUInt64 <<< 24) |||
          ((b.get! 4).toUInt64 <<< 32) ||| ((b.get! 5).toUInt64 <<< 40) |||
          ((b.get! 6).toUInt64 <<< 48) ||| ((b.get! 7).toUInt64 <<< 56)
      | .big =>
          ((b.get! 0).toUInt64 <<< 56) ||| ((b.get! 1).toUInt64 <<< 48) |||
          ((b.get! 2).toUInt64 <<< 40) ||| ((b.get! 3).toUInt64 <<< 32) |||
          ((b.get! 4).toUInt64 <<< 24) ||| ((b.get! 5).toUInt64 <<< 16) |||
          ((b.get! 6).toUInt64 <<< 8) ||| (b.get! 7).toUInt64 := by
  unfold u64From
  cases r.endian <;> rfl

end Reader

/-! ## Header consistency -/

theorem parseHeader_rejects_small {data : ByteArray} (h : data.size < 8) :
    ∃ e, parseHeader data = .error e ∧ e.status = .parse ∧ e.stage = .header := by
  refine ⟨{ status := .parse, stage := .header, offset := 0,
            message := "buffer too small for TIFF header" }, ?_, rfl, rfl⟩
  unfold parseHeader
  split
  · rfl
  · rename_i h'
    exact absurd h h'

/-- A file smaller than 4 bytes is never accepted as a DNG/TIFF header. -/
theorem isDngHeader_false_of_small {data : ByteArray} (h : data.size < 4) :
    isDngHeader data = false := by
  unfold isDngHeader
  simp [h]

/-- The quick signature test rejects what the parser would reject for size. -/
theorem parseHeader_needs_isDngHeader_size {data : ByteArray}
    (h : isDngHeader data = true) : ¬ data.size < 4 := by
  unfold isDngHeader at h
  by_cases hsz : data.size < 4
  · simp [hsz] at h
  · exact hsz

end Dng
