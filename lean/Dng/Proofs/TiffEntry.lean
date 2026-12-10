import Dng.Proofs.TiffWrite
import Dng.Tiff

/-!
# IFD entries the writer emits parse back

`ifdEntry tag typ val` (SHORT or LONG, count 1, inline value) read by
`parseEntryRow`/`Entry.uintAt` from a little-endian classic-TIFF document
yields `tag`, `typ`, count 1, an inline data offset, and the value `val`.
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem u16le_toNat (a b : UInt8) :
    (a.toUInt16 ||| (b.toUInt16 <<< 8)).toNat = a.toNat + 256 * b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
  simp only [show (8 : UInt16).toNat % 16 = 8 by rfl]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 8 < 2 ^ 16), Nat.mul_comm b.toNat,
    or_pow_mul _ _ 8 (by omega)]
  omega

theorem decU16_le (b : ByteArray) (i : Nat) :
    (decU16 false b i).toNat = (b.get! i).toNat + 256 * (b.get! (i + 1)).toNat := by
  simp only [decU16, Bool.false_eq_true, if_false]
  exact u16le_toNat _ _

theorem decU32_le (b : ByteArray) (i : Nat) :
    (decU32 false b i).toNat = (b.get! i).toNat + 256 * (b.get! (i + 1)).toNat +
      65536 * (b.get! (i + 2)).toNat + 16777216 * (b.get! (i + 3)).toNat := by
  simp only [decU32, Bool.false_eq_true, if_false]
  exact u32le_toNat _ _ _ _

/-- The entry an `ifdEntry tag typ val` row parses to. -/
def wEntry (pos tag typ : Nat) : Entry :=
  { tag := UInt16.ofNat tag, typ := UInt16.ofNat typ, count := 1,
    typeSize := tiffTypeSize (UInt16.ofNat typ), dataOff := pos + 8, inlineCap := 4 }

theorem ifdEntry_eq (tag typ val : Nat) : ifdEntry tag typ val =
    [UInt8.ofNat (tag % 256), UInt8.ofNat (tag / 256 % 256),
     UInt8.ofNat (typ % 256), UInt8.ofNat (typ / 256 % 256), 1, 0, 0, 0] ++
    (if typ == 3 then [UInt8.ofNat (val % 256), UInt8.ofNat (val / 256 % 256), 0, 0]
     else [UInt8.ofNat (val % 65536 % 256), UInt8.ofNat (val % 65536 / 256 % 256),
           UInt8.ofNat (val / 65536 % 65536 % 256), UInt8.ofNat (val / 65536 % 65536 / 256 % 256)]) := by
  unfold ifdEntry le32L le16L
  split <;> rfl

theorem toNat_ofNat8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

theorem parseEntryRow_ifdEntry (doc : Document) (pos tag typ val : Nat)
    (hbig : doc.bigEndian = false) (htiff : doc.bigtiff = false)
    (htyp : typ = 3 ∨ typ = 4) (htag : tag < 65536)
    (hsz : pos + 12 ≤ doc.data.size)
    (hb : ∀ k, k < 12 → doc.data.get! (pos + k) = (ifdEntry tag typ val).getD k 0) :
    parseEntryRow doc pos 12 4 { data := doc.data, pos, endian := .little } =
      .ok (wEntry pos tag typ) := by
  have R : ∀ k, k < 12 → ((doc.data.extract pos (pos + 12)).get! k).toNat =
      ((ifdEntry tag typ val).getD k 0).toNat := by
    intro k hk; rw [extract_get! _ _ _ _ (by omega) hsz, hb k hk]
  rw [ifdEntry_eq] at R
  have r0 := R 0 (by decide); have r1 := R 1 (by decide)
  have r2 := R 2 (by decide); have r3 := R 3 (by decide)
  have r4 := R 4 (by decide); have r5 := R 5 (by decide)
  have r6 := R 6 (by decide); have r7 := R 7 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons_append, toNat_ofNat8] at r0 r1 r2 r3 r4 r5 r6 r7
  have htagE : decU16 false (doc.data.extract pos (pos + 12)) 0 = UInt16.ofNat tag := by
    apply UInt16.toNat_inj.mp
    rw [decU16_le, r0, show 0 + 1 = 1 from rfl, r1, UInt16.toNat_ofNat']
    omega
  have htypE : decU16 false (doc.data.extract pos (pos + 12)) 2 = UInt16.ofNat typ := by
    apply UInt16.toNat_inj.mp
    rw [decU16_le, r2, show 2 + 1 = 3 from rfl, r3, UInt16.toNat_ofNat']
    omega
  have hcnt : decU32 false (doc.data.extract pos (pos + 12)) 4 = 1 := by
    apply UInt32.toNat_inj.mp
    rw [decU32_le, r4, show 4 + 1 = 5 from rfl, r5, show 4 + 2 = 6 from rfl, r6,
      show 4 + 3 = 7 from rfl, r7]
    rfl
  have hts : tiffTypeSize (UInt16.ofNat typ) ≠ 0 := by
    rcases htyp with rfl | rfl <;> decide
  have hts8 : tiffTypeSize (UInt16.ofNat typ) ≤ 4 := by
    rcases htyp with rfl | rfl <;> decide
  have hts4 : 1 * tiffTypeSize (UInt16.ofNat typ) ≤ 4 := by
    rcases htyp with rfl | rfl <;> decide
  unfold parseEntryRow
  simp [Reader.readBytes, hsz, hbig, htiff, htagE, htypE, hcnt, hts, hts4, wEntry, hts8, show ¬ (18446744073709551615 < tiffTypeSize (UInt16.ofNat typ)) by omega]
  rfl

theorem wEntry_uintAt (doc : Document) (pos tag typ val : Nat)
    (hbig : doc.bigEndian = false)
    (htyp : typ = 3 ∨ typ = 4) (hval : val < (if typ = 3 then 65536 else 4294967296))
    (hsz : pos + 12 ≤ doc.data.size)
    (hb : ∀ k, k < 12 → doc.data.get! (pos + k) = (ifdEntry tag typ val).getD k 0) :
    (wEntry pos tag typ).uintAt doc 0 = some (UInt64.ofNat val) := by
  have R : ∀ k, 8 ≤ k → k < 12 → (doc.data.get! (pos + k)).toNat =
      ((ifdEntry tag typ val).getD k 0).toNat := by
    intro k _ hk; rw [hb k hk]
  rw [ifdEntry_eq] at R
  rcases htyp with rfl | rfl
  · have r8 := R 8 (by decide) (by decide); have r9 := R 9 (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons_append, toNat_ofNat8,
      beq_self_eq_true, if_true, List.nil_append] at r8 r9
    simp only [if_true] at hval
    have h16 : decU16 false doc.data (pos + 8) = UInt16.ofNat val := by
      apply UInt16.toNat_inj.mp
      rw [decU16_le, show pos + 8 + 1 = pos + 9 by omega, r8, r9, UInt16.toNat_ofNat']
      omega
    simp [Entry.uintAt, wEntry, hbig, h16, show ¬ pos + 8 + 2 > doc.data.size by omega]
    refine ⟨by decide, by simp [tiffTypeSize]; omega, ?_⟩
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_ofNat', UInt16.toNat_ofNat']
    omega
  · have r8 := R 8 (by decide) (by decide); have r9 := R 9 (by decide) (by decide)
    have r10 := R 10 (by decide) (by decide); have r11 := R 11 (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons_append, toNat_ofNat8,
      show ((4 : Nat) == 3) = false by rfl, Bool.false_eq_true, if_false, List.nil_append]
      at r8 r9 r10 r11
    simp only [show ¬ (4 = 3) by omega, if_false] at hval
    have h32 : decU32 false doc.data (pos + 8) = UInt32.ofNat val := by
      apply UInt32.toNat_inj.mp
      rw [decU32_le, show pos + 8 + 1 = pos + 9 by omega, show pos + 8 + 2 = pos + 10 by omega,
        show pos + 8 + 3 = pos + 11 by omega, r8, r9, r10, r11, UInt32.toNat_ofNat']
      omega
    simp [Entry.uintAt, wEntry, hbig, h32, show ¬ pos + 8 + 4 > doc.data.size by omega]
    refine ⟨by decide, by simp [tiffTypeSize]; omega, ?_⟩
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
    omega

end Dng
