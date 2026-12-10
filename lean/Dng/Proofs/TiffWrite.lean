import Dng.Encode.Tiff
import Dng.Tiff

/-!
# Layout of `tiffWriteMono16`

The strip payload sits at byte 8, and the IFD offset in the header points
just past it (word aligned).  `parseHeader` reads back a little-endian classic
TIFF whose first IFD is that offset.
-/

set_option linter.unusedSimpArgs false

namespace Dng

def tiffStrip (w h comp pred : Nat) (samples : Array Nat) : ByteArray :=
  if comp == 7 then ljpegEncode w h pred samples else ⟨le16Bytes samples⟩

def tiffIfdOff (w h comp pred : Nat) (samples : Array Nat) : Nat :=
  8 + (tiffStrip w h comp pred samples).size + (tiffStrip w h comp pred samples).size % 2

theorem tiffWrite_data (w h comp pred : Nat) (samples : Array Nat) :
    (tiffWriteMono16 w h comp pred samples).data =
      (#[0x49, 0x49, 42, 0] : Array UInt8) ++ (le32L (tiffIfdOff w h comp pred samples)).toArray ++
        (tiffStrip w h comp pred samples).data ++
        ((if (tiffStrip w h comp pred samples).size % 2 == 1 then ([0] : List UInt8) else []) ++
          (le16L 9 ++ ([(256, 4, w), (257, 4, h), (258, 3, 16), (259, 3, comp), (262, 3, 1),
            (273, 4, 8), (277, 3, 1), (278, 4, h),
            (279, 4, (tiffStrip w h comp pred samples).size)].flatMap
              (fun (t, ty, v) => ifdEntry t ty v)) ++ le32L 0 : List UInt8)).toArray := by
  simp [tiffWriteMono16, tiffIfdOff, tiffStrip, ByteArray.append, ByteArray.copySlice,
    Array.extract]


theorem or_pow_mul (x m k : Nat) (hx : x < 2 ^ k) : x ||| 2 ^ k * m = 2 ^ k * m + x := by
  rw [Nat.or_comm, Nat.two_pow_add_eq_or_of_lt hx]

theorem u32le_toNat (a b c d : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
      a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  simp only [show (8 : UInt32).toNat % 32 = 8 by rfl, show (16 : UInt32).toNat % 32 = 16 by rfl,
    show (24 : UInt32).toNat % 32 = 24 by rfl]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d.toNat * 2 ^ 24 < 2 ^ 32)]
  rw [Nat.mul_comm b.toNat, Nat.mul_comm c.toNat, Nat.mul_comm d.toNat]
  rw [or_pow_mul _ _ 8 (by omega), or_pow_mul _ _ 16 (by omega), or_pow_mul _ _ 24 (by omega)]
  omega

theorem extract_get! (d : ByteArray) (s e i : Nat) (h : s + i < e) (he : e ≤ d.size) :
    (d.extract s e).get! i = d.get! (s + i) := by
  simp only [ByteArray.get!, ByteArray.extract, ByteArray.copySlice]
  have hds : d.data.size = d.size := rfl
  have hE : ByteArray.empty.data = #[] := rfl
  rw [hE]
  simp only [Array.extract_empty, Array.empty_append, Array.append_empty]
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ (s + i) (by omega)]
  simp [Array.getElem_extract]

/-- `parseHeader` on any buffer starting `II 42 0` + a LE32 offset. -/
theorem parseHeader_le (d : ByteArray) (off : Nat) (hsz : 8 ≤ d.size) (hoff : off < 2 ^ 32)
    (h0 : d.get! 0 = 0x49) (h1 : d.get! 1 = 0x49) (h2 : d.get! 2 = 42) (h3 : d.get! 3 = 0)
    (h4 : d.get! 4 = UInt8.ofNat (off % 256)) (h5 : d.get! 5 = UInt8.ofNat (off / 256 % 256))
    (h6 : d.get! 6 = UInt8.ofNat (off / 65536 % 256))
    (h7 : d.get! 7 = UInt8.ofNat (off / 16777216 % 256)) :
    parseHeader d = .ok { bigEndian := false, bigtiff := false, firstIfd := off } := by
  have key : off % 256 ||| (off / 256 % 256) <<< 8 % 4294967296 |||
      (off / 65536 % 256) <<< 16 % 4294967296 ||| (off / 16777216 % 256) <<< 24 % 4294967296
      = off := by
    simp only [Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : off / 256 % 256 * 2 ^ 8 < 4294967296),
      Nat.mod_eq_of_lt (by omega : off / 65536 % 256 * 2 ^ 16 < 4294967296),
      Nat.mod_eq_of_lt (by omega : off / 16777216 % 256 * 2 ^ 24 < 4294967296)]
    rw [Nat.mul_comm (off / 256 % 256), Nat.mul_comm (off / 65536 % 256),
      Nat.mul_comm (off / 16777216 % 256)]
    rw [or_pow_mul _ _ 8 (by omega), or_pow_mul _ _ 16 (by omega), or_pow_mul _ _ 24 (by omega)]
    omega
  unfold parseHeader
  simp only [h0, h1, show ¬ d.size < 8 by omega, if_false]
  simp [Reader.setPos, Reader.readU16, Reader.readU32, Reader.readBytes, Reader.u16From, Reader.u32From, show 2 + 2 ≤ d.size by omega,
    show 4 + 4 ≤ d.size by omega, extract_get! d, h2, h3, h4, h5, h6, h7, key]
  rfl

theorem get!_prefix (a b : Array UInt8) (k : Nat) (hk : k < a.size) :
    (⟨a ++ b⟩ : ByteArray).get! k = a[k] := by
  show (a ++ b)[k]! = _
  rw [getElem!_pos _ k (by simp; omega), Array.getElem_append_left hk]

/-- **TIFF writer header.** `parseHeader` reads the writer's output as a
little-endian classic TIFF whose first IFD sits right after the strip. -/
theorem parseHeader_tiffWrite (w h comp pred : Nat) (samples : Array Nat)
    (hoff : tiffIfdOff w h comp pred samples < 2 ^ 32) :
    parseHeader (tiffWriteMono16 w h comp pred samples) =
      .ok { bigEndian := false, bigtiff := false,
            firstIfd := tiffIfdOff w h comp pred samples } := by
  generalize hoffd : tiffIfdOff w h comp pred samples = off at hoff
  have hD := tiffWrite_data w h comp pred samples
  rw [hoffd] at hD
  generalize tiffWriteMono16 w h comp pred samples = D at hD
  obtain ⟨arr⟩ := D
  simp only at hD
  subst hD
  rw [Array.append_assoc, Array.append_assoc]
  have hH : (#[0x49, 0x49, 42, 0] : Array UInt8) ++ (le32L off).toArray =
      #[0x49, 0x49, 42, 0, UInt8.ofNat (off % 256), UInt8.ofNat (off / 256 % 256),
        UInt8.ofNat (off / 65536 % 256), UInt8.ofNat (off / 16777216 % 256)] := by
    have hl : le32L off = [UInt8.ofNat (off % 256), UInt8.ofNat (off / 256 % 256),
        UInt8.ofNat (off / 65536 % 256), UInt8.ofNat (off / 16777216 % 256)] := by
      unfold le32L le16L
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega),
        congrArg UInt8.ofNat (by omega), congrArg UInt8.ofNat (by omega)⟩
    rw [hl]; rfl
  rw [← Array.append_assoc, hH]
  apply parseHeader_le _ off (by show 8 ≤ (Array.size _); simp) hoff <;>
    (rw [get!_prefix _ _ _ (by simp)]; rfl)

theorem extract_mid (P X Y : Array UInt8) :
    (P ++ X ++ Y).extract P.size (P.size + X.size) = X := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
    simp

/-- **Strip placement.** The bytes at `[8, 8 + n)` of the writer's output
(the StripOffsets/StripByteCounts window it records) are exactly the strip. -/
theorem tiffWrite_strip (w h comp pred : Nat) (samples : Array Nat) :
    (tiffWriteMono16 w h comp pred samples).extract 8
      (8 + (tiffStrip w h comp pred samples).size) = tiffStrip w h comp pred samples := by
  apply ByteArray.ext
  have hD := tiffWrite_data w h comp pred samples
  have hL : (le32L (tiffIfdOff w h comp pred samples)).length = 4 := by simp [le32L, le16L]
  have hP : ((#[0x49, 0x49, 42, 0] : Array UInt8) ++
      (le32L (tiffIfdOff w h comp pred samples)).toArray).size = 8 := by simp [hL]
  have hE : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hE]
  rw [hD]
  have hx := extract_mid ((#[0x49, 0x49, 42, 0] : Array UInt8) ++
      (le32L (tiffIfdOff w h comp pred samples)).toArray)
    (tiffStrip w h comp pred samples).data
    ((if (tiffStrip w h comp pred samples).size % 2 == 1 then ([0] : List UInt8) else []) ++
          (le16L 9 ++ ([(256, 4, w), (257, 4, h), (258, 3, 16), (259, 3, comp), (262, 3, 1),
            (273, 4, 8), (277, 3, 1), (278, 4, h),
            (279, 4, (tiffStrip w h comp pred samples).size)].flatMap
              (fun (t, ty, v) => ifdEntry t ty v)) ++ le32L 0 : List UInt8)).toArray
  rw [hP] at hx
  simp only [Nat.add_sub_cancel_left, Nat.zero_add, Array.extract_empty, Array.empty_append,
    Array.append_empty]
  simpa using hx

end Dng
