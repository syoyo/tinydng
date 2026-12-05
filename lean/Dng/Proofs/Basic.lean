import Dng.Basic

namespace Dng

namespace Reader

theorem readU8_pos {r : Reader} {b : UInt8} {r' : Reader}
    (h : r.readU8 = some (b, r')) : r'.pos = r.pos + 1 := by
  unfold Reader.readU8 at h
  split at h
  · cases h
    rfl
  · cases h

theorem readBytes_size {r : Reader} {n : Nat} {b : ByteArray} {r' : Reader}
    (h : r.readBytes n = some (b, r')) : b.size = n := by
  unfold Reader.readBytes at h
  split at h
  · rename_i hle
    cases h
    simp [Nat.min_eq_left hle, Nat.add_sub_cancel_left]
  · cases h

theorem readBytes_pos {r : Reader} {n : Nat} {b : ByteArray} {r' : Reader}
    (h : r.readBytes n = some (b, r')) : r'.pos = r.pos + n := by
  unfold Reader.readBytes at h
  split at h
  · cases h
    rfl
  · cases h

theorem readU16_pos {r : Reader} {v : UInt16} {r' : Reader}
    (h : r.readU16 = some (v, r')) : r'.pos = r.pos + 2 := by
  unfold Reader.readU16 at h
  split at h
  · rename_i b r'' hb
    have hp := readBytes_pos hb
    cases h
    exact hp
  · cases h

theorem readU32_pos {r : Reader} {v : UInt32} {r' : Reader}
    (h : r.readU32 = some (v, r')) : r'.pos = r.pos + 4 := by
  unfold Reader.readU32 at h
  split at h
  · rename_i b r'' hb
    have hp := readBytes_pos hb
    cases h
    exact hp
  · cases h

theorem readU64_pos {r : Reader} {v : UInt64} {r' : Reader}
    (h : r.readU64 = some (v, r')) : r'.pos = r.pos + 8 := by
  unfold Reader.readU64 at h
  split at h
  · rename_i b r'' hb
    have hp := readBytes_pos hb
    cases h
    exact hp
  · cases h

end Reader

end Dng