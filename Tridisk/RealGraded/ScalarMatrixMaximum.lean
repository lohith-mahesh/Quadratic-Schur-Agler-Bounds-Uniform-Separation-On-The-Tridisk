import Tridisk.RealGraded.MatrixCompression
import Tridisk.Foundations.UnitCorners
import Tridisk.Foundations.TorusMaximum

/-! The torus computes the scalar norm also at every finite matrix size.
Test a matrix by scalar corners and apply the scalar maximum principle. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate

theorem scalarEval_le_on_closedPolydisk {a : Type} [Fintype a] [DecidableEq a]
    (p : a → a → Polynomial 3) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ r) :
    ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r := by
  intro z hz
  rw [Matrix.l2_opNorm_def]
  apply norm_le_of_unit_corners _ hr
  intro x y hx hy
  let q : Polynomial 3 := ∑ i, ∑ j, MvPolynomial.C (conj (y i) * x j) * p i j
  have he (w : Fin 3 → ℂ) :
      MvPolynomial.eval w q =
        ⟪y, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a) (scalarEval p w)) x⟫_ℂ := by
    simp only [q, map_sum, map_mul, MvPolynomial.eval_C, PiLp.inner_apply, RCLike.inner_apply']
    change (∑ i, ∑ j, conj (y i) * x j * MvPolynomial.eval w (p i j)) =
      ∑ i, conj (y i) * ∑ j, MvPolynomial.eval w (p i j) * x j
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ‖⟪y, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a) (scalarEval p z)) x⟫_ℂ‖ ≤ r
  rw [← he]
  obtain ⟨w, hw⟩ := exists_torus_eval_norm_ge q ⟨z, hz⟩
  refine hw.trans ?_
  rw [he]
  calc
    _ ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a) (scalarEval p w.val) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖scalarEval p w.val‖ * ‖x‖) := mul_le_mul_of_nonneg_left
      ((scalarEval p w.val).l2_opNorm_mulVec x) (norm_nonneg _)
    _ ≤ r := by simpa [hx, hy] using hp w.val w.property

end Tridisk.RealGraded
