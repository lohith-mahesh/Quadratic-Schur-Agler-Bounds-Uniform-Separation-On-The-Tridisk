import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact entry and inverse-residual checks for a group of contact-jet rows. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row4 (j : Fin 18) : jetMinorEntryCheck 4 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row4 : jetResidualCap 4 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row5 (j : Fin 18) : jetMinorEntryCheck 5 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row5 : jetResidualCap 5 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row6 (j : Fin 18) : jetMinorEntryCheck 6 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row6 : jetResidualCap 6 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
