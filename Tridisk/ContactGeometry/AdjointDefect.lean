import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Two pointwise defect bounds for the partially defined contraction
blocks used in the local moment comparison. -/

namespace Tridisk.ContactGeometry

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem contraction_adjoint_defect (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) (y : F) :
    ‖y - A ((ContinuousLinearMap.adjoint A) y)‖^2 ≤ ‖y‖^2 - ‖(ContinuousLinearMap.adjoint A) y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), ← A.adjoint_inner_left, inner_self_eq_norm_sq]
  have h := (A.le_opNorm ((ContinuousLinearMap.adjoint A) y)).trans
    (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg ((ContinuousLinearMap.adjoint A) y)))
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
  linarith only [hs]

theorem contraction_forward_defect (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) (x : E) :
    ‖x - (ContinuousLinearMap.adjoint A) (A x)‖^2 ≤ ‖x‖^2 - ‖A x‖^2 := by
  have hA' : ‖(ContinuousLinearMap.adjoint A)‖ ≤ 1 := by simpa using hA
  simpa using contraction_adjoint_defect (ContinuousLinearMap.adjoint A) hA' x

end Tridisk.ContactGeometry
