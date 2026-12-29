import Tridisk.RealGraded.ComparableCompleteBound
import Tridisk.RealGraded.HilbertGradedGrams
import Tridisk.RealGraded.HilbertGradeOperators

/-! The comparable-Gram bound extends to arbitrary middle Hilbert spaces
equipped with a real form. -/

namespace Tridisk.RealGraded

open scoped Matrix.L2OpNorm InnerProductSpace

variable {E a : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype a] [DecidableEq a]

/-- The complete estimate for asymmetric real graded triples with
comparable incoming and outgoing linear Grams. -/
theorem comparableHilbertGrams_bound (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    (hu₁ : ∀ i, ‖u i‖ ≤ 1) (hv₁ : ∀ i, ‖v i‖ ≤ 1)
    (hmixed : ∀ i j, hilbertRealGram v u i j = hilbertRealGram v u j i)
    (hcomp : (hilbertRealGram u u - hilbertRealGram v v).PosSemidef ∨
      (hilbertRealGram v v - hilbertRealGram u u).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ r) :
    ∃ A : Operator (HilbertMatrixGrade a E),
      (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u v (hilbertMatrixCoord x)) ∧
      ‖A‖ ≤ gamma * r := by
  apply exists_comparableHilbertGradedOperator F p u v hu hv hu₁ hv₁ hmixed hcomp
    (mul_nonneg gamma_pos.le hr)
  intro n U V hU hV hM hC
  exact comparableGrams_bound p hr hp U V hU hV hM hC


theorem HilbertRealForm.mixed_inner_symm_of_realGram (F : HilbertRealForm E)
    (u v : Fin 3 → E) (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    (hmixed : ∀ i j, hilbertRealGram v u i j = hilbertRealGram v u j i) :
    ∀ i j, ⟪v i, u j⟫_ℂ = ⟪v j, u i⟫_ℂ := by
  intro i j
  apply Complex.ext
  · exact hmixed i j
  · rw [F.inner_im_zero (v i) (hv i) (u j) (hu j),
      F.inner_im_zero (v j) (hv j) (u i) (hu i)]

/-- The bound for the actual commuting contraction tuple, with matrix
coefficients interpreted entrywise by polynomial functional calculus. -/
theorem comparableHilbertGrams_functional_calculus (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    (hu₁ : ∀ i, ‖u i‖ ≤ 1) (hv₁ : ∀ i, ‖v i‖ ≤ 1)
    (hmixed : ∀ i j, hilbertRealGram v u i j = hilbertRealGram v u j i)
    (hcomp : (hilbertRealGram u u - hilbertRealGram v v).PosSemidef ∨
      (hilbertRealGram v v - hilbertRealGram u u).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ r) :
    let T := hilbertGradeTuple u v hu₁ hv₁ (F.mixed_inner_symm_of_realGram u v hu hv hmixed)
    ∃ A : Operator (HilbertMatrixGrade a E),
      (∀ x i, (A x) i = ∑ j, evaluate (p i j) T (x j)) ∧ ‖A‖ ≤ gamma * r := by
  obtain ⟨A, hA, hAn⟩ := comparableHilbertGrams_bound F p u v hu hv hu₁ hv₁ hmixed hcomp hr hp
  refine ⟨A, ?_, hAn⟩
  intro x i
  apply hilbertGradeCoord.injective
  have h := congrArg (fun y : a → HilbertGrade E => y i) (hA x)
  simpa only [hilbertMatrixCoord_apply, hilbertGradedEval_eq_matrix_evaluate p u v hu₁ hv₁
    (F.mixed_inner_symm_of_realGram u v hu hv hmixed)] using h

end Tridisk.RealGraded
