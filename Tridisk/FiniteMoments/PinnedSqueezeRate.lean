import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic

/-!
# A quantitative rate for the pinned moment squeeze

The reciprocal cosine appearing in the sine-vector compression is at most
(1+pi^2/N^2) for (Ngeq 3). The analytic error estimate below applies to
any lower and upper tests satisfying the squeeze.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal

theorem one_half_le_pinnedCosine {N : ℕ} (hN : 3 ≤ N) :
    1 / 2 ≤ Real.cos (Real.pi / N) := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN')

theorem pinnedCosine_pos {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / N) :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (one_half_le_pinnedCosine hN)

theorem pinnedSecant_le_one_add_sq {N : ℕ} (hN : 3 ≤ N) :
    (Real.cos (Real.pi / N))⁻¹ ≤ 1 + (Real.pi / N) ^ 2 := by
  rw [← one_div, div_le_iff₀ (pinnedCosine_pos hN)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / N)
  have hmul := mul_nonneg (sub_nonneg.mpr (one_half_le_pinnedCosine hN))
    (sq_nonneg (Real.pi / N))
  linarith

/-- An explicit relative (N^{-2}) error bound for the pinned upper test. -/
theorem pinnedSqueeze_relative_error {N : ℕ} (hN : 3 ≤ N) {lower exactNorm upper : ℝ≥0∞}
    (hlower : lower ≤ exactNorm) (hupper : exactNorm ≤ upper) (hfin : exactNorm < ⊤)
    (hsqueeze : upper ≤ ENNReal.ofReal ((Real.cos (Real.pi / N))⁻¹) * lower) :
    0 ≤ upper.toReal - exactNorm.toReal ∧
      upper.toReal - exactNorm.toReal ≤ (Real.pi / N) ^ 2 * exactNorm.toReal := by
  let B := ENNReal.ofReal (1 + (Real.pi / N) ^ 2) * exactNorm
  have hB : upper ≤ B :=
    hsqueeze.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pinnedSecant_le_one_add_sq hN)) hlower)
  have hBfin : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono (hB.trans_lt hBfin).ne hupper), ?_⟩
  have h := ENNReal.toReal_mono hBfin.ne hB
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  linarith

end Tridisk.FiniteMoments
