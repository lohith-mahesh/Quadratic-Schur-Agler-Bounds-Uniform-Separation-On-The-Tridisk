import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Homogenization of the quartic-path test at a contact with a null
Hessian direction. This is a necessary condition, not a branch exclusion. -/

namespace Tridisk.ContactGeometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The inequality tested at all paths with coefficient one extends to the
whole block form. The pure transverse block supplies the slice at zero. -/
theorem nullDirectionBlock_nonneg (Q : E → ℝ) (l : E →ₗ[ℝ] ℝ) {a : ℝ}
    (hQ : ∀ k : ℝ, ∀ x, Q (k • x) = k^2 * Q x)
    (haxis : ∀ x, 0 ≤ Q x) (hpath : ∀ x, 0 ≤ Q x + l x + a) :
    ∀ x t, 0 ≤ Q x + t * l x + t^2*a := by
  intro x t
  by_cases ht : t = 0
  · simpa [ht] using haxis x
  have h := mul_nonneg (sq_nonneg t) (hpath (t⁻¹ • x))
  rw [hQ, map_smul, smul_eq_mul] at h
  have he : t^2 * ((t⁻¹)^2 * Q x + t⁻¹ * l x + a) = Q x + t * l x + t^2*a := by
    field_simp [ht]
    ring
  rwa [he] at h

end Tridisk.ContactGeometry
