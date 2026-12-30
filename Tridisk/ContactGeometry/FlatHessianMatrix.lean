import Tridisk.ContactGeometry.FlatContactRephasing
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Express the directional statement using the Euclidean operator norm
of the real angular Hessian. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial FiniteMoments
open scoped ENNReal Matrix.L2OpNorm InnerProductSpace

theorem realQuadraticForm_le_euclideanOperatorNorm
    (H : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    |realQuadraticForm H v| ≤ ‖H‖ * ∑ j, (v j)^2 := by
  let x : EuclideanSpace ℝ (Fin 3) := v
  let y := (EuclideanSpace.equiv (Fin 3) ℝ).symm (H *ᵥ x)
  have hform : realQuadraticForm H v = ⟪x,y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change realQuadraticForm H v = dotProduct (H *ᵥ v) (star v)
    simp only [Matrix.mulVec,dotProduct,realQuadraticForm,Pi.star_apply,star_trivial,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hform,← Real.norm_eq_abs]
  calc
    _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖H‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec H x) (norm_nonneg _)
    _ = ‖H‖ * ‖x‖^2 := by ring
    _ = _ := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x,Real.norm_eq_abs,sq_abs]

theorem pinnedNorm_nearlyFlatContact_of_Hessian_norm
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h : ∀ x : ClosedPolydisk 3, ‖eval x.val p‖ ≤ 1)
    (z : Torus 3) (hz : ‖eval z.val p‖ = 1)
    (H : Matrix (Fin 3) (Fin 3) ℝ)
    (hH : ∀ v, angularHessianDirections p z.val v = realQuadraticForm H v)
    (hsmall : ‖H‖ ≤ 4/10^18) :
    pinnedNorm 2 p < ENNReal.ofReal (1155/1000) := by
  apply pinnedNorm_nearlyFlatContact p hp h z hz
  intro v
  rw [hH]
  exact (realQuadraticForm_le_euclideanOperatorNorm H v).trans
    (mul_le_mul_of_nonneg_right hsmall (Finset.sum_nonneg fun i _ => sq_nonneg _))

end Tridisk.ContactGeometry

