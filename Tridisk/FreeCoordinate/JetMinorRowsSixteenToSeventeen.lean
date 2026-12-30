import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact entry and inverse-residual checks for a group of contact-jet rows. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row16 (j : Fin 18) : jetMinorEntryCheck 16 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row16 : jetResidualCap 16 * 10^30 ≤ jetMinorScale := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_row17 (j : Fin 18) : jetMinorEntryCheck 17 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_row17 : jetResidualCap 17 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
