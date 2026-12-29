import Tridisk.Certificates.BalancedPlaneCoverChunk0
import Tridisk.Certificates.BalancedPlaneCoverChunk1
import Tridisk.Certificates.BalancedPlaneCoverChunk2
import Tridisk.Certificates.BalancedPlaneCoverChunk3
import Tridisk.Certificates.BalancedPlaneCoverChunk4
import Tridisk.Certificates.BalancedPlaneCoverChunk5
import Tridisk.Certificates.BalancedPlaneCoverChunk6
import Tridisk.Certificates.BalancedPlaneCoverChunk7
import Mathlib.Data.Fin.VecNotation

namespace Tridisk.Certificates.BalancedPlane

set_option maxHeartbeats 0
set_option maxRecDepth 4000

private def hints : Fin 64 → Tree := ![hint0, hint1, hint2, hint3, hint4, hint5, hint6, hint7, hint8, hint9, hint10, hint11, hint12, hint13, hint14, hint15, hint16, hint17, hint18, hint19, hint20, hint21, hint22, hint23, hint24, hint25, hint26, hint27, hint28, hint29, hint30, hint31, hint32, hint33, hint34, hint35, hint36, hint37, hint38, hint39, hint40, hint41, hint42, hint43, hint44, hint45, hint46, hint47, hint48, hint49, hint50, hint51, hint52, hint53, hint54, hint55, hint56, hint57, hint58, hint59, hint60, hint61, hint62, hint63]

private theorem all_hints (i : Fin 64) :
    (hints i).check 6 (prefixBox 6 0 i.val initialBox) = true := by
  fin_cases i
  · exact hint0_checked
  · exact hint1_checked
  · exact hint2_checked
  · exact hint3_checked
  · exact hint4_checked
  · exact hint5_checked
  · exact hint6_checked
  · exact hint7_checked
  · exact hint8_checked
  · exact hint9_checked
  · exact hint10_checked
  · exact hint11_checked
  · exact hint12_checked
  · exact hint13_checked
  · exact hint14_checked
  · exact hint15_checked
  · exact hint16_checked
  · exact hint17_checked
  · exact hint18_checked
  · exact hint19_checked
  · exact hint20_checked
  · exact hint21_checked
  · exact hint22_checked
  · exact hint23_checked
  · exact hint24_checked
  · exact hint25_checked
  · exact hint26_checked
  · exact hint27_checked
  · exact hint28_checked
  · exact hint29_checked
  · exact hint30_checked
  · exact hint31_checked
  · exact hint32_checked
  · exact hint33_checked
  · exact hint34_checked
  · exact hint35_checked
  · exact hint36_checked
  · exact hint37_checked
  · exact hint38_checked
  · exact hint39_checked
  · exact hint40_checked
  · exact hint41_checked
  · exact hint42_checked
  · exact hint43_checked
  · exact hint44_checked
  · exact hint45_checked
  · exact hint46_checked
  · exact hint47_checked
  · exact hint48_checked
  · exact hint49_checked
  · exact hint50_checked
  · exact hint51_checked
  · exact hint52_checked
  · exact hint53_checked
  · exact hint54_checked
  · exact hint55_checked
  · exact hint56_checked
  · exact hint57_checked
  · exact hint58_checked
  · exact hint59_checked
  · exact hint60_checked
  · exact hint61_checked
  · exact hint62_checked
  · exact hint63_checked

/-- The exact finite probe grid excludes the intermediate balanced-plane rectangle. -/
theorem intermediate_rectangle {x : Fin 2 → ℝ}
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 9 / 32) (h2 : 1 / 16 ≤ x 1) (h3 : x 1 ≤ 9 / 16) :
    Excluded x :=
  check_all hints all_hints (initialBox_encloses h0 h1 h2 h3)


end Tridisk.Certificates.BalancedPlane
