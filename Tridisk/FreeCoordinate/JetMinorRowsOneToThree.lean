import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact entry and inverse-residual checks for a group of contact-jet rows. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row1 (j : Fin 18) : jetMinorEntryCheck 1 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row1 : jetResidualCap 1 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row2 (j : Fin 18) : jetMinorEntryCheck 2 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row2 : jetResidualCap 2 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row3 (j : Fin 18) : jetMinorEntryCheck 3 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row3 : jetResidualCap 3 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
