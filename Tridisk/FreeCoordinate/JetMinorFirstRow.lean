import Tridisk.FreeCoordinate.JetMinorResidual

/-! Exact integer certificate for the first row of the contact minor. -/
namespace Tridisk.FreeCoordinate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorEntry_firstRow (j : Fin 18) : jetMinorEntryCheck 0 j = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem jetMinorResidual_firstRow : jetResidualCap 0 * 10^30 ≤ jetMinorScale := by
  decide +kernel

end Tridisk.FreeCoordinate
