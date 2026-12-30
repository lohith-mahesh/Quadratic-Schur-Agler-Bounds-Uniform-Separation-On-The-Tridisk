import Tridisk.UniformQuotient.PolynomialPeaks

/-! # Moving a smaller disk into a peak window -/

open Complex Metric

namespace Tridisk.UniformQuotient

noncomputable section

/-- The disk map with real translation parameter, followed by a rotation. -/
def diskWindowMap (ζ : ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ζ * (((a : ℂ) + w) / (1 + (a : ℂ) * w))

/-- A window at a boundary point contains the image of a prescribed smaller
closed disk for a suitable real translation parameter strictly below one. -/
theorem exists_diskWindowMap_near_center {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hr : 0 < r) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ w : ℂ, ‖w‖ ≤ ρ → dist (diskWindowMap ζ a w) ζ < r := by
  let ε := min (1 / 2) (r * (1 - ρ) / (2 * (1 + ρ)))
  have hp : 0 < 1 + ρ := by linarith
  have hq : 0 < 1 - ρ := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hr hq) (by positivity))
  have hε' : ε ≤ 1 / 2 := min_le_left _ _
  let a := 1 - ε
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  refine ⟨a, ha, ha', fun w hw ↦ ?_⟩
  let D := 1 + (a : ℂ) * w
  have hmul : ‖(a : ℂ) * w‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha'.le).trans hw
  have hD : 1 - ρ ≤ ‖D‖ := by
    have h := norm_sub_le D ((a : ℂ) * w)
    have he : D - (a : ℂ) * w = 1 := by dsimp [D]; ring
    rw [he, norm_one] at h
    linarith
  have hd : D ≠ 0 := norm_pos_iff.mp (hq.trans_le hD)
  have hsub : (((a : ℂ) + w) / D - 1) = ((a : ℂ) - 1) * (1 - w) / D := by
    field_simp [hd]
    dsimp [D]
    ring
  have hm : ‖(a : ℂ) - 1‖ = ε := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have he : a - 1 = -ε := by dsimp [a]; ring
    rw [he, abs_neg, abs_of_pos hε]
  rw [dist_eq_norm, diskWindowMap]
  change ‖ζ * (((a : ℂ) + w) / D) - ζ‖ < r
  rw [show ζ * (((a : ℂ) + w) / D) - ζ = ζ * ((((a : ℂ) + w) / D) - 1) by ring, hsub]
  rw [norm_mul, hζ, one_mul, norm_div, norm_mul, hm]
  calc
    ε * ‖1 - w‖ / ‖D‖ ≤ ε * (1 + ρ) / (1 - ρ) := by
      apply div_le_div₀ (by positivity) ?_ hq hD
      exact mul_le_mul_of_nonneg_left ((norm_sub_le (1 : ℂ) w).trans
        (by rw [norm_one]; linarith)) hε.le
    _ ≤ r / 2 := by
      have he := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ρ))).mp
        (min_le_right (1 / 2) (r * (1 - ρ) / (2 * (1 + ρ))))
      exact (div_le_iff₀ hq).mpr (by nlinarith)
    _ < r := half_lt_self hr

end
end Tridisk.UniformQuotient

