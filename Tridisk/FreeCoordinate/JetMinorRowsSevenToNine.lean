import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact entry and inverse-residual checks for a group of contact-jet rows. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row7 (j : Fin 18) : jetMinorEntryCheck 7 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row7 : jetResidualCap 7 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row8 (j : Fin 18) : jetMinorEntryCheck 8 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row8 : jetResidualCap 8 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row9 (j : Fin 18) : jetMinorEntryCheck 9 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row9 : jetResidualCap 9 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
