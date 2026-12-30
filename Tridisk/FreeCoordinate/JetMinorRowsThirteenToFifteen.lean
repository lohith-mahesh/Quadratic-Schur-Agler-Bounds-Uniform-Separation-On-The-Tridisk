import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact entry and inverse-residual checks for a group of contact-jet rows. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row13 (j : Fin 18) : jetMinorEntryCheck 13 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row13 : jetResidualCap 13 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row14 (j : Fin 18) : jetMinorEntryCheck 14 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row14 : jetResidualCap 14 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row15 (j : Fin 18) : jetMinorEntryCheck 15 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row15 : jetResidualCap 15 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
