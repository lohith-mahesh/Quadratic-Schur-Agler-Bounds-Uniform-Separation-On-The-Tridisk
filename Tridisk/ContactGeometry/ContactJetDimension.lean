import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Lean.Elab.Tactic.Omega

/-! The dimension count for five real conditions per contact. -/

namespace Tridisk.ContactGeometry

/-- The real coefficient space for the ten complex tridisk monomials of
total degree at most two. -/
abbrev TridiskQuadraticCoefficients := Fin 10 → ℂ

/-- An injective five-jet map on quadratic coefficients requires at least
four contacts. The analytic argument supplies the injectivity. -/
theorem four_contacts_of_injective_fiveJet {ι : Type*} [Fintype ι]
    (J : TridiskQuadraticCoefficients →ₗ[ℝ] (ι → Fin 5 → ℝ))
    (hJ : Function.Injective J) : 4 ≤ Fintype.card ι := by
  have h := LinearMap.finrank_le_finrank_of_injective hJ
  have h' : (20 : ℕ) ≤ Fintype.card ι * 5 := by
    simpa only [TridiskQuadraticCoefficients,Module.finrank_pi_fintype,Module.finrank_pi,
      Complex.finrank_real_complex,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Module.finrank_self,mul_one] using h
  omega

end Tridisk.ContactGeometry
