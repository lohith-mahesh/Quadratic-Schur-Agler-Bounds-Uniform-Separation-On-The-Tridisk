import Tridisk.RealGraded.CompleteBound
import Tridisk.RealGraded.UnitNormalization
import Tridisk.RealGraded.CompleteSharpness
import Tridisk.RealGraded.MatrixTorusMaximum

/-! The real graded tridisk bound with the sharp factor at all finite
matrix levels and for polynomials of arbitrary degree. -/

namespace Tridisk.RealGraded

open scoped Matrix.L2OpNorm

variable {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]

theorem complete_real_graded_bound (p : a → a → Polynomial 3) (u : Fin 3 → n → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ R) :
    ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤ gamma * R :=
  complete_torus_bound_of_unit_bound hR
    (fun _ _ _ q v hv hq => complete_bound_unit q v hv hR hq) p u hu hp

/-- The torus maximum in the comparison is attained. -/
theorem complete_real_graded_bound_at_maximum (p : a → a → Polynomial 3)
    (u : Fin 3 → n → ℝ) (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) :
    ∃ z ∈ Torus 3, (∀ w ∈ Torus 3, ‖scalarEval p w‖ ≤ ‖scalarEval p z‖) ∧
      ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤
        gamma * ‖scalarEval p z‖ := by
  obtain ⟨z, hz, hmax⟩ := scalarEval_attains_torus_max p
  exact ⟨z, hz, hmax, complete_real_graded_bound p u hu (norm_nonneg _) hmax⟩

/-- The least factor valid for all finite coefficient sizes, middle grades,
and polynomial degrees; the scalar equilateral witness forces the lower bound. -/
theorem complete_real_graded_isLeast :
    IsLeast {C : ℝ | ∀ (a n : Type) [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
      (p : a → a → Polynomial 3) (u : Fin 3 → n → ℝ)
      (_hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) (R : ℝ), 0 ≤ R →
      (∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ R) →
      ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤ C * R} gamma := by
  refine ⟨fun _ _ _ _ _ _ p u hu _ hr hp => complete_real_graded_bound p u hu hr hp, ?_⟩
  intro C hC
  apply gamma_le_of_equilateral_graded_bound
  apply hC Unit (Fin 2) (fun _ _ => equilateralPolynomial) equilateralVector
    (fun i => (equilateralVector_unit i).le) (3 * (alpha + 1) / gamma)
  · exact div_nonneg (by linarith only [alpha_bounds.1]) gamma_pos.le
  · intro z hz
    exact equilateral_scalarEval_max.2 ⟨z, hz, rfl⟩

end Tridisk.RealGraded
