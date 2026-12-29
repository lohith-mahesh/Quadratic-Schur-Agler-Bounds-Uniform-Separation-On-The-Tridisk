import Tridisk.RealGraded.RealGradedBound
import Tridisk.RealGraded.HilbertGradedGrams
import Tridisk.RealGraded.HilbertGradeOperators

/-! Theorem 6.1 for arbitrary middle Hilbert spaces. -/

namespace Tridisk.RealGraded

open scoped Matrix.L2OpNorm InnerProductSpace

variable {E a : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype a] [DecidableEq a]

/-- The sharp complete bound on the complexification of any real Hilbert
middle grade. No finite-dimensional hypothesis is imposed on that grade. -/
theorem complete_real_graded_hilbert_bound (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hsub : ∀ i, ‖u i‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ R) :
    ∃ A : Operator (HilbertMatrixGrade a E),
      (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u u (hilbertMatrixCoord x)) ∧
      ‖A‖ ≤ gamma * R :=
  exists_symmetricHilbertGradedOperator F p u hu hsub (mul_nonneg gamma_pos.le hR)
    (fun _ U hU => complete_real_graded_bound p U hU hR hp)

theorem complete_real_graded_hilbert_bound_at_maximum (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hsub : ∀ i, ‖u i‖ ≤ 1) :
    ∃ z ∈ Torus 3, (∀ w ∈ Torus 3, ‖scalarEval p w‖ ≤ ‖scalarEval p z‖) ∧
      ∃ A : Operator (HilbertMatrixGrade a E),
        (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u u (hilbertMatrixCoord x)) ∧
        ‖A‖ ≤ gamma * ‖scalarEval p z‖ := by
  obtain ⟨z, hz, hmax⟩ := scalarEval_attains_torus_max p
  exact ⟨z, hz, hmax, complete_real_graded_hilbert_bound F p u hu hsub (norm_nonneg _) hmax⟩

theorem HilbertRealForm.inner_symm (F : HilbertRealForm E)
    {x y : E} (hx : x ∈ F.realSpace) (hy : y ∈ F.realSpace) :
    ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ := by
  have hstar : star ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ := by
    apply Complex.ext
    · exact Complex.conj_re _
    · change (starRingEnd ℂ ⟪x,y⟫_ℂ).im = _
      rw [Complex.conj_im, F.inner_im_zero x hx y hy, neg_zero]
  exact hstar.symm.trans (inner_conj_symm y x)

/-- The bound in terms of the actual polynomial functional calculus of the
commuting contraction tuple, with entrywise matrix coefficients. -/
theorem complete_real_graded_functional_calculus (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hsub : ∀ i, ‖u i‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ R) :
    let T := hilbertGradeTuple u u hsub hsub (fun i j => F.inner_symm (hu i) (hu j))
    ∃ A : Operator (HilbertMatrixGrade a E),
      (∀ x i, (A x) i = ∑ j, evaluate (p i j) T (x j)) ∧ ‖A‖ ≤ gamma * R := by
  obtain ⟨A, hA, hAn⟩ := complete_real_graded_hilbert_bound F p u hu hsub hR hp
  refine ⟨A, ?_, hAn⟩
  intro x i
  apply hilbertGradeCoord.injective
  have h := congrArg (fun y : a → HilbertGrade E => y i) (hA x)
  simpa only [hilbertMatrixCoord_apply, hilbertGradedEval_eq_matrix_evaluate p u u hsub hsub
    (fun i j => F.inner_symm (hu i) (hu j))] using h

end Tridisk.RealGraded
