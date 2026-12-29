import Tridisk.RealGraded.Blocks
import Tridisk.Foundations.CoordinateChanges
import Tridisk.Foundations.QuadraticPolynomial

/-! The ordered coefficient formula agrees with ordinary polynomial
substitution whenever the three grade operators commute. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix

noncomputable section
variable {n a : Type*} [Fintype n] [DecidableEq n]

theorem wordBlock_monomial (u v : Fin 3 → n → ℂ) (m : Fin 3 →₀ ℕ) :
    wordBlock u v (monomialLetters m) =
      (List.ofFn fun i : Fin 3 => gradedBlock u v i ^ m i).prod := by
  simp [wordBlock, monomialLetters, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.map_replicate, List.prod_replicate, Function.comp_def]

private def gradeAlgebra (u v : Fin 3 → n → ℂ) :
    Subalgebra ℂ (Matrix (Grade n) (Grade n) ℂ) :=
  Algebra.adjoin ℂ (Set.range (gradedBlock u v))

private def gradeLift (u v : Fin 3 → n → ℂ) (i : Fin 3) : gradeAlgebra u v :=
  ⟨gradedBlock u v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private noncomputable def gradeAlgebraComm (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) :
    CommSemiring (gradeAlgebra u v) :=
  Algebra.adjoinCommSemiringOfComm ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact gradedBlock_commute u v h i j)

def gradedHom (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) :
    Polynomial 3 →ₐ[ℂ] Matrix (Grade n) (Grade n) ℂ :=
  letI := gradeAlgebraComm u v h
  (gradeAlgebra u v).val.comp (MvPolynomial.aeval (gradeLift u v))

@[simp] theorem gradedHom_X (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) (i : Fin 3) :
    gradedHom u v h (MvPolynomial.X i) = gradedBlock u v i := by
  letI := gradeAlgebraComm u v h
  change (gradeAlgebra u v).val (MvPolynomial.aeval (gradeLift u v) (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
  rfl

theorem gradedHom_eq_sum (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) (p : Polynomial 3) :
    gradedHom u v h p = p.sum (fun d c => c • wordBlock u v (monomialLetters d)) := by
  classical
  letI := gradeAlgebraComm u v h
  change (gradeAlgebra u v).val (MvPolynomial.aeval (gradeLift u v) p) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, MvPolynomial.sum_def]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, AlgHom.commutes, ← List.prod_ofFn, map_list_prod, wordBlock_monomial]
  simp only [List.map_ofFn, Function.comp_apply, map_pow, gradeLift]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

theorem gradedEval_eq_gradedHom (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) (i j : a × Grade n) :
    gradedEval p u v i j = gradedHom u v h (p i.1 j.1) i.2 j.2 := by
  simp only [gradedHom_eq_sum, gradedEval, MvPolynomial.sum_def, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem graded_eval_coordinateScale (p : a → a → Polynomial 3) (u : Fin 3 → n → ℂ)
    (r : Fin 3 → ℂ) :
    gradedEval (fun i j => coordinateScale r (p i j)) u u =
      gradedEval p (fun i j => r i * u i j) (fun i j => r i * u i j) := by
  let v := fun i j => r i * u i j
  have hv (i j : Fin 3) : (∑ k, v i k * v j k) = ∑ k, v j k * v i k := by
    simp [mul_comm]
  have hu (i j : Fin 3) : (∑ k, u i k * u j k) = ∑ k, u j k * u i k := by
    simp [mul_comm]
  have h : (gradedHom u u hu).comp (coordinateScale r) = gradedHom v v hv := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coordinateScale_X, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, gradedHom_X, ← Algebra.smul_def]
    ext a b
    rcases a with x | (j | x) <;> rcases b with x | (k | x) <;> simp [v, gradedBlock]
  ext i j
  rw [gradedEval_eq_gradedHom _ _ _ hu, gradedEval_eq_gradedHom _ _ _ hv]
  exact congrArg (fun f : Polynomial 3 →ₐ[ℂ] Matrix (Grade n) (Grade n) ℂ =>
    f (p i.1 j.1) i.2 j.2) h

end
end Tridisk.RealGraded
