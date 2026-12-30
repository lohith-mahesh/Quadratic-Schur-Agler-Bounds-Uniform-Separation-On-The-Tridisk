import Tridisk.UniformQuotient.PeakEnvelope

/-! # Uniform peak windows for coordinate recovery -/

open Complex Metric Set Filter
open scoped Topology

namespace Tridisk.UniformQuotient

/-- The sum of moduli of the other peaks in a peak's neighborhood. -/
theorem tsum_encodingPeak_others_le (n : ℕ) {z : ℂ} (hz₁ : ‖z‖ ≤ 1)
    (hz : z ∈ (separatedPeak n).neighborhood) :
    (∑' j, if j = n then 0 else ‖encodingPeak j z‖) ≤ 2 * peakBudget n := by
  refine Real.tsum_le_of_sum_range_le (fun j ↦ by split_ifs <;> positivity) (fun N ↦ ?_)
  have h := sum_encodingPeak_elsewhere ((Finset.range N).filter (fun j ↦ j ≠ n)) n hz₁ hz
    (fun e ↦ (Finset.mem_filter.mp e).2 rfl)
  simpa only [Finset.sum_filter, ne_eq, ite_not] using h

/-- On a small disk window around the center, the selected peak is close to
one and all other peaks have small combined modulus. -/
theorem exists_encodingPeak_window (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → dist z (separatedPeak n).center < r →
      ‖encodingPeak n z - 1‖ ≤ 3 * peakBudget n ∧
      (∑' j, if j = n then 0 else ‖encodingPeak j z‖) ≤ 2 * peakBudget n := by
  have h := (encodingPeak_continuous n).continuousAt (x := (separatedPeak n).center)
  obtain ⟨r, hr, hh⟩ := Metric.continuousAt_iff.mp h (peakBudget n) (peakBudget_pos n)
  refine ⟨min r (separatedPeak n).radius, lt_min hr (separatedPeak n).radius_pos, fun z hz hd ↦ ?_⟩
  have hzn : z ∈ (separatedPeak n).neighborhood :=
    mem_closedBall.mpr (hd.le.trans (min_le_right _ _))
  refine ⟨?_, tsum_encodingPeak_others_le n hz hzn⟩
  have he := hh (hd.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at he
  have hb : ‖encodingPeak n (separatedPeak n).center - 1‖ = 2 * peakBudget n := by
    rw [encodingPeak_at_center]
    have heq : (((1 - 2 * peakBudget n : ℝ) : ℂ) - 1) = -((2 * peakBudget n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (peakBudget_pos n).le)]
  calc
    ‖encodingPeak n z - 1‖ ≤
        ‖encodingPeak n z - encodingPeak n (separatedPeak n).center‖ +
        ‖encodingPeak n (separatedPeak n).center - 1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * peakBudget n := by linarith

end Tridisk.UniformQuotient

