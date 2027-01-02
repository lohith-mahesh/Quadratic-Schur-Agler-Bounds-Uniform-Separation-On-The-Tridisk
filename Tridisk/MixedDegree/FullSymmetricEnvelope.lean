import Tridisk.MixedDegree.SymmetricConstantEnvelope
import Tridisk.MixedDegree.FullSymmetricRepresentation

/-! Equation (4.8) specialized to permutation-symmetric tridisk quadratics. -/

namespace Tridisk

open scoped ENNReal

/-- Equation (4.8) for the full permutation-symmetric coefficient chart. Here
`b` is the off-diagonal matrix entry, i.e. half the mixed monomial coefficient. -/
theorem fullSymmetricPolynomial_free_eq_maximum (a b ℓ c : ℂ) :
    ∃ (t : ℝ) (ζ : ℂ), 0 ≤ t ∧ t ≤ 1 ∧ ‖ζ‖ = 1 ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ η : ℂ, ‖η‖ = 1 →
        symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) s η ≤
          symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) t ζ) ∧
      schurAglerNorm (homogeneousLift (fullSymmetricPolynomial a b ℓ c)) =
        ENNReal.ofReal (symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) t ζ) := by
  refine symmetricConstant_free_eq_maximum (homogeneousLift (fullSymmetricPolynomial a b ℓ c))
    c (3*ℓ) (3*(a+2*b)) (3*(a-b)) ?_ ?_
  · obtain ⟨A, _, hA⟩ := exists_symmetric_homogeneousLift _
      (fullSymmetricPolynomial_totalDegree_le a b ℓ c)
    exact ⟨A, hA.symm⟩
  · intro z
    rw [homogeneousLift_fullSymmetricPolynomial]
    simp [fullSymmetricLiftMean, fullSymmetricLiftVariance] <;> ring

/-- For any permutation-symmetric polynomial of total degree at most two,
extract its four coefficient parameters and determine the free lifted
Schur–Agler norm as the attained mean/variance envelope. -/
theorem fullPermutationSymmetric_free_eq_maximum (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) :
    ∃ (a b ℓ c : ℂ) (t : ℝ) (ζ : ℂ),
      p = fullSymmetricPolynomial a b ℓ c ∧ 0 ≤ t ∧ t ≤ 1 ∧ ‖ζ‖ = 1 ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ η : ℂ, ‖η‖ = 1 →
        symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) s η ≤
          symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) t ζ) ∧
      schurAglerNorm (homogeneousLift p) =
        ENNReal.ofReal (symmetricConstantEnvelopeValue c (3*ℓ) (3*(a+2*b)) (3*(a-b)) t ζ) := by
  obtain ⟨a, b, ℓ, c, rfl⟩ := exists_fullSymmetricPolynomial p hp hperm
  obtain ⟨t, ζ, ht, ht', hζ, hmax, hEq⟩ := fullSymmetricPolynomial_free_eq_maximum a b ℓ c
  exact ⟨a, b, ℓ, c, t, ζ, rfl, ht, ht', hζ, hmax, hEq⟩

end Tridisk

