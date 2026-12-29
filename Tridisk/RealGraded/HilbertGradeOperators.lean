import Tridisk.RealGraded.HilbertGradedEvaluation
import Tridisk.RealGraded.Evaluation

/-! The Hilbert block model consists of actual commuting contractions.
Its matrix-level action is coefficientwise polynomial functional calculus. -/

namespace Tridisk.RealGraded

open scoped Matrix InnerProductSpace

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def hilbertGradeLinear (u v : Fin 3 → E) (i : Fin 3) :
    HilbertGradeL2 E →ₗ[ℂ] HilbertGradeL2 E :=
  hilbertGradeCoord.symm.toLinearMap.comp ((hilbertGradeBlock u v i).comp hilbertGradeCoord.toLinearMap)

private theorem hilbertGradeLinear_apply (u v : Fin 3 → E) (i : Fin 3)
    (x : HilbertGradeL2 E) :
    hilbertGradeCoord (hilbertGradeLinear u v i x) =
      (0, (hilbertGradeCoord x).1 • u i, ⟪v i, (hilbertGradeCoord x).2.1⟫_ℂ) := by
  simp [hilbertGradeLinear, hilbertGradeBlock]

private theorem hilbertGradeLinear_norm_le (u v : Fin 3 → E) (i : Fin 3)
    (hu : ‖u i‖ ≤ 1) (hv : ‖v i‖ ≤ 1) (x : HilbertGradeL2 E) :
    ‖hilbertGradeLinear u v i x‖ ≤ (1 : ℝ) * ‖x‖ := by
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hilbertGrade_norm_sq, hilbertGrade_norm_sq x, hilbertGradeLinear_apply]
  let y := hilbertGradeCoord x
  have h₁ : ‖y.1 • u i‖ ≤ ‖y.1‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  have h₂ : ‖⟪v i, y.2.1⟫_ℂ‖ ≤ ‖y.2.1‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hh₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have hh₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  change ‖(0 : ℂ)‖^2 + (‖y.1 • u i‖^2 + ‖⟪v i,y.2.1⟫_ℂ‖^2) ≤
    ‖y.1‖^2 + (‖y.2.1‖^2 + ‖y.2.2‖^2)
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  linarith only [hh₁, hh₂, sq_nonneg ‖y.2.2‖]

/-- The two successive Hilbert shifts, assembled as a contraction tuple. -/
def hilbertGradeTuple (u v : Fin 3 → E) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ i j, ⟪v i,u j⟫_ℂ = ⟪v j,u i⟫_ℂ) :
    ContractionTuple 3 (HilbertGradeL2 E) where
  operator i := (hilbertGradeLinear u v i).mkContinuous 1 (hilbertGradeLinear_norm_le u v i (hu i) (hv i))
  contractive i := LinearMap.mkContinuous_norm_le _ zero_le_one _
  commutes i j := by
    change _ * _ = _ * _
    ext1 x
    apply hilbertGradeCoord.injective
    simp only [ContinuousLinearMap.mul_apply, LinearMap.mkContinuous_apply, hilbertGradeLinear_apply,
      inner_smul_right, zero_smul, h i j]

theorem hilbertGradeTuple_apply (u v : Fin 3 → E) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) (h : ∀ i j, ⟪v i,u j⟫_ℂ = ⟪v j,u i⟫_ℂ)
    (i : Fin 3) (x : HilbertGradeL2 E) :
    hilbertGradeCoord ((hilbertGradeTuple u v hu hv h).operator i x) =
      hilbertGradeBlock u v i (hilbertGradeCoord x) := by
  change hilbertGradeCoord (hilbertGradeLinear u v i x) = _
  rw [hilbertGradeLinear_apply]
  rfl

private theorem eval_hilbertGradeWord (u v : Fin 3 → E)
    (T : ContractionTuple 3 (HilbertGradeL2 E))
    (hT : ∀ i x, hilbertGradeCoord (T.operator i x) = hilbertGradeBlock u v i (hilbertGradeCoord x))
    (l : List (Fin 3)) (x : HilbertGradeL2 E) :
    hilbertGradeCoord ((l.map T.operator).prod x) =
      hilbertGradeWord u v l (hilbertGradeCoord x) := by
  induction l generalizing x with
  | nil => simp [hilbertGradeWord]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, hT, ih]
    rfl

theorem evaluate_hilbertGradeTuple_coord (p : Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ i j, ⟪v i,u j⟫_ℂ = ⟪v j,u i⟫_ℂ) (x : HilbertGradeL2 E) :
    hilbertGradeCoord (evaluate p (hilbertGradeTuple u v hu hv h) x) =
      ∑ d ∈ p.support, p.coeff d • hilbertGradeWord u v (monomialLetters d) (hilbertGradeCoord x) := by
  let T := hilbertGradeTuple u v hu hv h
  have he d : (List.ofFn fun i : Fin 3 => T.operator i ^ d i).prod =
      ((monomialLetters d).map T.operator).prod := by
    simp [monomialLetters, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_replicate,
      List.prod_replicate, Function.comp_def]
  change hilbertGradeCoord (evaluate p T x) = _
  simp only [evaluate, MvPolynomial.sum_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_sum, map_smul, he]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_hilbertGradeWord u v T (hilbertGradeTuple_apply u v hu hv h)]


/-- A matrix evaluation assembled by the graded operator agrees with applying
the scalar polynomial functional calculus in each coefficient entry. -/
theorem hilbertGradedEval_eq_matrix_evaluate {a : Type} [Fintype a]
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ i j, ⟪v i,u j⟫_ℂ = ⟪v j,u i⟫_ℂ) (x : HilbertMatrixGrade a E) (i : a) :
    hilbertGradedEval p u v (hilbertMatrixCoord x) i =
      hilbertGradeCoord (∑ j, evaluate (p i j) (hilbertGradeTuple u v hu hv h) (x j)) := by
  simp only [ContinuousLinearMap.sum_apply, hilbertGradedEval, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    hilbertMatrixCoord_apply, evaluate_hilbertGradeTuple_coord]


end
end Tridisk.RealGraded
