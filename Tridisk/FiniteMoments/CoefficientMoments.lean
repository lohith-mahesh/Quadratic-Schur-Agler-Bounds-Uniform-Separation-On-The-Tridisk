import Tridisk.FiniteMoments.GramPolynomial

/-!
# Polynomial coefficient moments as linear maps

Taking the coefficients in a degree ball and passing to the quotient by the
Gram kernel is linear. A retained monomial is sent to its basis class.
-/

namespace Tridisk.FiniteMoments
open scoped ComplexOrder

variable {d N : ℕ} {G : Gram d N}

noncomputable def polynomialVectorLinear (N : ℕ) :
    Polynomial d →ₗ[ℂ] Vectors d N where
  toFun := polynomialVector N
  map_add' p q := by
    ext a
    simp [MvPolynomial.coeff_add]
  map_smul' c p := by
    ext a
    simp [MvPolynomial.coeff_smul]

noncomputable def polynomialMomentLinear (hG : G.PosSemidef) :
    Polynomial d →ₗ[ℂ] GramHilbert hG :=
  (gramKernel G).mkQ.comp (polynomialVectorLinear N)

theorem polynomialMomentLinear_apply (hG : G.PosSemidef) (p : Polynomial d) :
    polynomialMomentLinear hG p = (gramKernel G).mkQ (polynomialVector N p) := rfl

theorem polynomialVector_monomial (a : DegreeBall d N) (c : ℂ)
    [DecidableEq (DegreeBall d N)] :
    polynomialVector N (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.val) c) =
      Pi.single a c := by
  classical
  ext b
  rw [polynomialVector_apply, MvPolynomial.coeff_monomial, Pi.single_apply]
  have h : Finsupp.equivFunOnFinite.symm a.val = Finsupp.equivFunOnFinite.symm b.val ↔ b = a := by
    rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff, eq_comm]
    exact Subtype.ext_iff.symm
  by_cases hab : b = a
  · subst b
    simp
  · simp [hab, (h.not.mpr hab), eq_comm]

end Tridisk.FiniteMoments
