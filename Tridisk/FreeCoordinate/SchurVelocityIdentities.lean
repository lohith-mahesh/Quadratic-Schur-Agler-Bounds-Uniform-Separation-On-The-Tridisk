import Tridisk.FreeCoordinate.SchurVelocity

/-! The enclosed solutions satisfy the original height and stationary angular
equations exactly at every canonical parameter in the certified box. -/

namespace Tridisk.FreeCoordinate.SchurVelocity

open SchurJetEnclosures
open scoped Matrix

theorem heightSolution_solves {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t) :
    selectedHeightJacobian (canonicalPoint t) *ᵥ heightSolution (canonicalPoint t) =
      heightSource (canonicalPoint t) := by
  have hd := SchurIntervalMatrices.determinant_ne_zero scale_pos
    (heightMatrixBox_sound (baseBoxes_sound ht)) heightPivot
  rw [heightSolution, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem velocity_solves {t : Fin 3 → ℝ} (ht : jetMinorParameterBox.Encloses S t) (k : Fin 4) :
    let x := canonicalPoint t
    let m := contactJetMonomial (heightContact x k)
    angularHessian m *ᵥ velocity x k = angularSource (direction (heightSolution x)) m := by
  dsimp only
  have hd := SchurIntervalMatrices.determinant_ne_zero scale_pos
    (angularHessianBox_sound (contactMonomials_sound (baseBoxes_sound ht) k)) (angularPivot k)
  unfold velocity
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

end Tridisk.FreeCoordinate.SchurVelocity
