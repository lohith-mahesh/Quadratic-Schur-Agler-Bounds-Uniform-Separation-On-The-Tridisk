import Tridisk.MixedDegree.FourVariableReduction
import Tridisk.MixedDegree.QuadraticDiskBound

/-! The unrestricted degree-two tridisk bounds of Theorem 4.1. -/

namespace Tridisk

open scoped ENNReal

theorem fourVariableDiskBound_upperBound : FourVariableDiskBound upperBound := by
  intro A hA u v huv hQ
  exact bilinear_le_quadraticDiskBound A hA u v huv hQ

theorem quadratic_schurAgler_le_upperBound (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    schurAglerNorm p ≤ ENNReal.ofReal upperBound * polydiskNorm p :=
  quadratic_schurAgler_le_of_fourVariableDiskBound (gamma_pos.le.trans gamma_lt_upperBound.le)
    fourVariableDiskBound_upperBound p hp

theorem quadraticConstant_le_upperBound : quadraticConstant ≤ ENNReal.ofReal upperBound :=
  (unrestrictedBounds_of_fourVariableDiskBound fourVariableDiskBound_upperBound).2

theorem unrestricted_quadratic_bounds :
    ENNReal.ofReal gamma ≤ quadraticConstant ∧ quadraticConstant ≤ ENNReal.ofReal upperBound :=
  unrestrictedBounds_of_fourVariableDiskBound fourVariableDiskBound_upperBound

end Tridisk
