import Tridisk.Certificates.PinnedDualChecks
import Tridisk.Certificates.CheckedElimination
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Checked positivity of the pinned dual blocks and of a slightly
tightened residual for both manuscript examples. -/

namespace Tridisk.Certificates.PinnedDual

open scoped Matrix

def integerDual (flat : Bool) (k : Fin 3) : IntegerMatrix 4 := dualBlockEntry flat k

def integerStrictResidual (flat : Bool) : IntegerMatrix 10 := strictResidualEntry flat

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem integerDual_accepted (flat : Bool) (k : Fin 3) :
    pivotCheck 4 1 (integerDual flat k) = true := by
  cases flat <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem integerStrictResidual_accepted (flat : Bool) :
    pivotCheck 10 1 (integerStrictResidual flat) = true := by
  cases flat <;> decide +kernel

private theorem isPSD_of_pivotCheck {n : ℕ} (A : IntegerMatrix n)
    (hs : ∀ i j, A i j = A j i) (h : pivotCheck n 1 A = true) :
    (realEntries A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, realEntries, hs j i]
  · have hx := pivotCheck_nonnegative (by decide : (0 : ℤ) < 1) hs h x
    simpa [dotProduct, Matrix.mulVec, qform, Finset.mul_sum, mul_assoc] using hx

theorem dualBlock_psd (flat : Bool) (k : Fin 3) :
    (realEntries (integerDual flat k)).PosSemidef := by
  apply isPSD_of_pivotCheck _ _ (integerDual_accepted flat k)
  revert k
  cases flat <;> decide +kernel

theorem strictResidual_psd (flat : Bool) :
    (realEntries (integerStrictResidual flat)).PosSemidef := by
  apply isPSD_of_pivotCheck _ _ (integerStrictResidual_accepted flat)
  cases flat <;> decide +kernel

end Tridisk.Certificates.PinnedDual
