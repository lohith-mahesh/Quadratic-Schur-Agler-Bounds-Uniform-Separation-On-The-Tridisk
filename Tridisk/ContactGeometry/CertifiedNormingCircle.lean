import Tridisk.ContactGeometry.NormingCircle
import Tridisk.ContactGeometry.SaturatedMatrixRepresentation

/-! The whole norming coordinate circle theorem, with the positive-weight
matrix cap discharged by the scalar saturation argument. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix
open scoped ENNReal Matrix.L2OpNorm

theorem axisMiddle_schurAgler_le_positive
    (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (hw : ∀ i, 0 < w i) (hW : ∑ i, w i = 1)
    (h : SaturatedAxisScalarBound w B) :
    schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380) := by
  have hp : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B) ≤ 1 := by
    rw [polydiskNorm_eq_torusNorm]
    refine iSup_le fun z => ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [map_add,eval_linearComponent]
    exact (norm_add_le _ _).trans (h z)
  obtain ⟨A,hA,hrep⟩ := saturated_matrix_representation w hw hW B hB hp
  apply axisMiddle_schurAgler_le_of_factorization w B A (fun i => (hw i).le) hW hA.le
  intro z
  rw [hrep]
  simp only [matrixQuadratic, Matrix.mulVec, dotProduct, weightedCenter,
    weightedMean,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If an entire coordinate circle of a degree-two tridisk polynomial is
norming, its Schur--Agler norm is bounded strictly below the equilateral
constant. The coordinate and the fixed phases are arbitrary. -/
theorem wholeNormingCircle_schurAgler_le
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (i : Fin 3) (z : Torus 3)
    (haxis : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖eval (Function.update z.val i ζ) p‖ = 1) :
    schurAglerNorm p ≤ ENNReal.ofReal (461/380) ∧ (461/380 : ℝ) < gamma :=
  ⟨wholeNormingCircle_schurAgler_le_of_positive axisMiddle_schurAgler_le_positive
    p hp h i z haxis, normingAxis_bound_lt_gamma⟩

end Tridisk.ContactGeometry

