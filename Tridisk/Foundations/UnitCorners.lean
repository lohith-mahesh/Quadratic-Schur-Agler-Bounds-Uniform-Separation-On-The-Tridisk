import Tridisk.Foundations.Norms

/-! Test a Hilbert-space operator norm by scalar corners between unit vectors. -/

namespace Tridisk

open scoped InnerProductSpace

theorem norm_le_of_unit_corners {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : Operator E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪y, A x⟫_ℂ‖ ≤ c) : ‖A‖ ≤ c := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) A]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc (fun x hx => ?_)
  change ‖A x‖ ≤ c
  by_cases hzero : A x = 0
  · simpa [hzero] using hc
  have hpos : 0 < ‖A x‖ := norm_pos_iff.mpr hzero
  let y := ((‖A x‖⁻¹ : ℝ) : ℂ) • A x
  have hy : ‖y‖ = 1 := by
    rw [show y = ((‖A x‖⁻¹ : ℝ) : ℂ) • A x from rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hnorm : ‖⟪y, A x⟫_ℂ‖ = ‖A x‖ := by
    rw [show y = ((‖A x‖⁻¹ : ℝ) : ℂ) • A x from rfl, inner_smul_left,
      inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), abs_of_pos hpos]
    rw [RCLike.norm_ofReal, abs_of_pos hpos, pow_two, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  simpa only [hnorm] using h x y hx hy

end Tridisk
