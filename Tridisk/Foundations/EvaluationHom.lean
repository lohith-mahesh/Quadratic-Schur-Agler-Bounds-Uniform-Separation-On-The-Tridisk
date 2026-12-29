import Tridisk.Foundations.Norms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! The commuting tuple generates a commutative algebra. Evaluating there
recovers the coordinate-ordered formula and makes multiplicativity explicit. -/

namespace Tridisk

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def operatorAlgebra (T : ContractionTuple d E) : Subalgebra ℂ (Operator E) :=
  Algebra.adjoin ℂ (Set.range T.operator)

private def operatorLift (T : ContractionTuple d E) (i : Fin d) : operatorAlgebra T :=
  ⟨T.operator i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private noncomputable def operatorAlgebraComm (T : ContractionTuple d E) :
    CommSemiring (operatorAlgebra T) :=
  Algebra.adjoinCommSemiringOfComm ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact T.commutes i j)

/-- Evaluation as an algebra homomorphism into bounded operators. -/
noncomputable def evaluationHom (T : ContractionTuple d E) : Polynomial d →ₐ[ℂ] Operator E :=
  letI := operatorAlgebraComm T
  (operatorAlgebra T).val.comp (MvPolynomial.aeval (operatorLift T))

theorem evaluationHom_eq_evaluate (T : ContractionTuple d E) (p : Polynomial d) :
    evaluationHom T p = evaluate p T := by
  classical
  letI := operatorAlgebraComm T
  change (operatorAlgebra T).val (MvPolynomial.aeval (operatorLift T) p) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  unfold evaluate
  rw [MvPolynomial.sum_def]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_mul, AlgHom.commutes, ← List.prod_ofFn, map_list_prod]
  simp only [List.map_ofFn, Function.comp_apply, map_pow, operatorLift]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

@[simp] theorem evaluationHom_X (T : ContractionTuple d E) (i : Fin d) :
    evaluationHom T (MvPolynomial.X i) = T.operator i := by
  letI := operatorAlgebraComm T
  change (operatorAlgebra T).val (MvPolynomial.aeval (operatorLift T) (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
  rfl

end Tridisk
