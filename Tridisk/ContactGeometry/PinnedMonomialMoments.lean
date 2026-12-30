import Tridisk.FiniteMoments.CoefficientMoments
import Tridisk.FiniteMoments.PinnedGrade

/-! Exact linear and quadratic monomial moments on a pinned Gram. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ComplexOrder

variable {d N : ℕ} {G : Gram d N}

private theorem exponent_coordinate (i : Fin d) :
    (Finsupp.equivFunOnFinite.symm (coordinate i) : Fin d →₀ ℕ) = Finsupp.single i 1 := by
  ext j
  simp [coordinate, Finsupp.single_apply, eq_comm]

private theorem exponent_sum (u v : Exponent d) :
    (Finsupp.equivFunOnFinite.symm (u+v) : Fin d →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm u + Finsupp.equivFunOnFinite.symm v := by
  ext j
  simp

noncomputable def coordinateIndex (i : Fin d) (hN : 1 ≤ N) : DegreeBall d N :=
  ⟨coordinate i, by simpa using hN⟩

noncomputable def coordinateSquareIndex (i : Fin d) (hN : 2 ≤ N) : DegreeBall d N :=
  ⟨coordinate i + coordinate i, by simpa [degree_add] using hN⟩

theorem pinnedMoment_X (hG : IsPinnedGram G) (i : Fin d) (hN : 1 ≤ N) :
    polynomialMomentLinear hG.posSemidef (X i) = pinnedBasis hG (coordinateIndex i hN) := by
  classical
  change polynomialMomentLinear hG.posSemidef (monomial (Finsupp.single i 1) 1) = _
  have hF : (Finsupp.equivFunOnFinite.symm (coordinateIndex i hN).val : Fin d →₀ ℕ) =
      Finsupp.single i 1 := exponent_coordinate i
  rw [← hF, polynomialMomentLinear_apply, polynomialVector_monomial] <;> rfl

theorem pinnedMoment_X_sq (hG : IsPinnedGram G) (i : Fin d) (hN : 2 ≤ N) :
    polynomialMomentLinear hG.posSemidef (X i ^ 2) =
      pinnedBasis hG (coordinateSquareIndex i hN) := by
  classical
  rw [pow_two]
  change polynomialMomentLinear hG.posSemidef
    (monomial (Finsupp.single i 1) 1 * monomial (Finsupp.single i 1) 1) = _
  rw [monomial_mul, one_mul]
  have hF : (Finsupp.equivFunOnFinite.symm (coordinateSquareIndex i hN).val : Fin d →₀ ℕ) =
      Finsupp.single i 1 + Finsupp.single i 1 := by
    change Finsupp.equivFunOnFinite.symm (coordinate i + coordinate i) = _
    rw [exponent_sum, exponent_coordinate]
  rw [← hF, polynomialMomentLinear_apply, polynomialVector_monomial] <;> rfl

noncomputable def coordinateProductIndex (i j : Fin d) (hN : 2 ≤ N) : DegreeBall d N :=
  ⟨coordinate i + coordinate j, by simpa [degree_add] using hN⟩

/-- The second monomial moment is the basis class of the sum of the two exponents. -/
theorem pinnedMoment_X_mul_X (hG : IsPinnedGram G) (hN : 2 ≤ N) (i j : Fin d) :
    polynomialMomentLinear hG.posSemidef (X i * X j) =
      pinnedBasis hG (coordinateProductIndex i j hN) := by
  classical
  change polynomialMomentLinear hG.posSemidef
    (monomial (Finsupp.single i 1) 1 * monomial (Finsupp.single j 1) 1) = _
  rw [monomial_mul, one_mul]
  have hF : (Finsupp.equivFunOnFinite.symm (coordinateProductIndex i j hN).val : Fin d →₀ ℕ) =
      Finsupp.single i 1 + Finsupp.single j 1 := by
    change Finsupp.equivFunOnFinite.symm (coordinate i + coordinate j) = _
    rw [exponent_sum, exponent_coordinate, exponent_coordinate]
  rw [← hF, polynomialMomentLinear_apply, polynomialVector_monomial] <;> rfl

end Tridisk.ContactGeometry
