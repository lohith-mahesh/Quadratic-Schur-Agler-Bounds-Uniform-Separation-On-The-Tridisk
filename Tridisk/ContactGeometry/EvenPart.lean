import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Common phase rotations separate the even part of a quadratic from its
linear term. This statement is pointwise in the original torus point. -/

namespace Tridisk.ContactGeometry

private theorem midpoint_bound {a b : ℂ} {M : ℝ}
    (h₁ : ‖a+b‖ ≤ M) (h₂ : ‖a-b‖ ≤ M) : ‖a‖ ≤ M := by
  have h := norm_add_le (a+b) (a-b)
  have he : (a+b)+(a-b) = 2*a := by ring
  rw [he, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  linarith

/-- On a common-rotation orbit, the constant and quadratic modulus add. -/
theorem evenPart_bound {c l q : ℂ} {M : ℝ}
    (h : ∀ u : ℂ, ‖u‖ = 1 → ‖c+u*l+u^2*q‖ ≤ M) :
    ‖c‖ + ‖q‖ ≤ M := by
  have hm (u : ℂ) (hu : ‖u‖ = 1) : ‖c+u^2*q‖ ≤ M := by
    apply midpoint_bound (b := u*l)
    · convert h u hu using 2; ring
    · convert h (-u) (by simpa using hu) using 2; ring
  by_cases hc : c = 0
  · simpa [hc] using hm 1 (by simp)
  by_cases hq : q = 0
  · simpa [hq] using hm 1 (by simp)
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hqp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let a : ℝ := ‖q‖ / ‖c‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ℂ)*c/q) (n := 2) (by decide)
  have hn : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, hu, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha, one_pow]
    exact (div_eq_iff hqp.ne').mpr (by simpa [a] using div_mul_cancel₀ ‖q‖ hcp.ne')
  have he : u^2*q = (a : ℂ)*c := by rw [hu, div_mul_cancel₀ _ hq]
  have h' := hm u hn
  rw [he, ← one_add_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul] at h'
  dsimp [a] at h'
  rwa [div_mul_cancel₀ _ hcp.ne'] at h'

end Tridisk.ContactGeometry
