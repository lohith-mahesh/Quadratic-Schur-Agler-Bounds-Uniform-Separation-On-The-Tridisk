import Tridisk.Foundations.EvaluationHom

/-! Complex coefficient matrices and their associated homogeneous quadratics. -/

namespace Tridisk

/-- Off-diagonal coefficients occur twice when the matrix is symmetric. -/
noncomputable def quadraticPolynomial {d : ℕ} (A : Fin d → Fin d → ℂ) : Polynomial d :=
  ∑ i, ∑ j, MvPolynomial.C (A i j) * (MvPolynomial.X i * MvPolynomial.X j)

theorem map_quadraticPolynomial {d : ℕ} {R : Type*} [Semiring R] [Algebra ℂ R]
    (f : Polynomial d →ₐ[ℂ] R) (A : Fin d → Fin d → ℂ) :
    f (quadraticPolynomial A) =
      ∑ i, ∑ j, A i j • (f (MvPolynomial.X i) * f (MvPolynomial.X j)) := by
  simp only [quadraticPolynomial, map_sum, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.smul_def]

theorem evaluate_quadraticPolynomial {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContractionTuple d E) (A : Fin d → Fin d → ℂ) :
    evaluate (quadraticPolynomial A) T = ∑ i, ∑ j, A i j • (T.operator i * T.operator j) := by
  rw [← evaluationHom_eq_evaluate, map_quadraticPolynomial]
  simp only [evaluationHom_X]

theorem eval_quadraticPolynomial {d : ℕ} (z : Fin d → ℂ) (A : Fin d → Fin d → ℂ) :
    MvPolynomial.eval z (quadraticPolynomial A) =
      ∑ i, ∑ j, A i j * (z i * z j) := by
  change MvPolynomial.aeval z (quadraticPolynomial A) = _
  rw [map_quadraticPolynomial]
  simp only [MvPolynomial.aeval_X, smul_eq_mul]

end Tridisk
