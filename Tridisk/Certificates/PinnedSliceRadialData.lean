import Tridisk.Certificates.PinnedSliceRadialMData
import Tridisk.Certificates.PinnedSliceRadialBData00
import Tridisk.Certificates.PinnedSliceRadialBData01
import Tridisk.Certificates.PinnedSliceRadialBData02
import Tridisk.Certificates.PinnedSliceRadialBData03
import Tridisk.Certificates.PinnedSliceRadialBData04
import Tridisk.Certificates.PinnedSliceRadialBData05
import Tridisk.Certificates.PinnedSliceRadialBData06
import Tridisk.Certificates.PinnedSliceRadialBData07

/-! The complete checked radial M/B tables, with exact indexed witnesses. -/

namespace Tridisk.Certificates

def radialRawBRows : List RadialRawB := radialRawBRows00 ++ radialRawBRows01 ++ radialRawBRows02 ++ radialRawBRows03 ++ radialRawBRows04 ++ radialRawBRows05 ++ radialRawBRows06 ++ radialRawBRows07

theorem radialRawBRows_ok : radialRawBRows.all (fun R => R.cell.check) = true := by
  simp only [radialRawBRows, List.all_append, radialRawBRows00_ok, radialRawBRows01_ok, radialRawBRows02_ok, radialRawBRows03_ok, radialRawBRows04_ok, radialRawBRows05_ok, radialRawBRows06_ok, radialRawBRows07_ok] <;> rfl

theorem radialRawBRows_length : radialRawBRows.length = 2719 := by
  simp only [radialRawBRows, List.length_append, radialRawBRows00_length, radialRawBRows01_length, radialRawBRows02_length, radialRawBRows03_length, radialRawBRows04_length, radialRawBRows05_length, radialRawBRows06_length, radialRawBRows07_length] <;> decide

theorem radialRawMRows_get_checked (i : ℕ) (hi : i < radialRawMRows.length) :
    (radialRawMRows[i]'hi).cell.check = true :=
  List.all_eq_true.mp radialRawMRows_ok _ (List.getElem_mem hi)

theorem radialRawBRows_get_checked (i : ℕ) (hi : i < radialRawBRows.length) :
    (radialRawBRows[i]'hi).cell.check = true :=
  List.all_eq_true.mp radialRawBRows_ok _ (List.getElem_mem hi)

end Tridisk.Certificates
