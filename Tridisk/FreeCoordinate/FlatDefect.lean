import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Positivity of the flat-contact defect once its rational coefficient
estimates have been checked. The transverse and null scales are kept distinct. -/

namespace Tridisk.FreeCoordinate

theorem transverse_power_bound (r x y : ℝ) (a b : ℕ)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hab : 2 ≤ a + b) :
    |x| ^ a * |y| ^ b ≤ (x ^ 2 + y ^ 2) * r ^ (a + b - 2) := by
  let m := max |x| |y|
  have hm₀ : 0 ≤ m := (abs_nonneg x).trans (le_max_left _ _)
  have hm : m ≤ r := max_le hx hy
  have hmsq : m ^ 2 ≤ x ^ 2 + y ^ 2 := by
    unfold m
    by_cases h : |x| ≤ |y|
    · rw [max_eq_right h, sq_abs]
      nlinarith only [sq_nonneg x]
    · rw [max_eq_left (le_of_not_ge h), sq_abs]
      nlinarith only [sq_nonneg y]
  calc
    _ ≤ m ^ a * m ^ b := mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
      (pow_nonneg (abs_nonneg _) _) (pow_nonneg hm₀ _)
    _ = m ^ 2 * m ^ (a + b - 2) := by
      rw [← pow_add, ← pow_add, show 2 + (a + b - 2) = a + b by omega]
    _ ≤ _ := mul_le_mul hmsq (pow_le_pow_left₀ hm₀ hm _) (pow_nonneg hm₀ _) (by positivity)

theorem transverse_linear_bound (x y : ℝ) (a b : ℕ) (hab : a + b = 1) :
    |x| ^ a * |y| ^ b ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have hchoice : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [pow_one, pow_zero, mul_one]
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
    rw [sq_abs]
    nlinarith only [sq_nonneg y]
  · simp only [pow_one, pow_zero, one_mul]
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
    rw [sq_abs]
    nlinarith only [sq_nonneg x]

theorem flat_defect_pos (α β κ x y t R : ℝ)
    (hα : 0 < α) (_hβ : 0 < β) (hdisc : κ ^ 2 < 4 * α * β)
    (hzero : ¬(x = 0 ∧ y = 0 ∧ t = 0))
    (hdefect : α * (x ^ 2 + y ^ 2) + β * t ^ 4 -
      κ * Real.sqrt (x ^ 2 + y ^ 2) * t ^ 2 ≤ R) :
    0 < R := by
  let u := Real.sqrt (x ^ 2 + y ^ 2)
  let v := t ^ 2
  have hu : u ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hV : v ^ 2 = t ^ 4 := by dsimp [v]; ring
  have hlong : 4 * α * (α * u ^ 2 + β * v ^ 2 - κ * u * v) =
      (2 * α * u - κ * v) ^ 2 + (4 * α * β - κ ^ 2) * v ^ 2 := by ring
  have hpositive : 0 < α * u ^ 2 + β * v ^ 2 - κ * u * v := by
    by_cases ht : t = 0
    · have hs : 0 < x ^ 2 + y ^ 2 := by
        by_cases hx : x = 0
        · have hy : y ≠ 0 := fun hy => hzero ⟨hx, hy, ht⟩
          simpa [hx] using sq_pos_of_ne_zero hy
        · linarith only [sq_pos_of_ne_zero hx, sq_nonneg y]
      simp only [v, ht, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero, hu]
      exact mul_pos hα hs
    · apply pos_of_mul_pos_right (a := 4 * α) _ (by positivity)
      rw [hlong]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hdisc)
        (sq_pos_of_ne_zero (pow_ne_zero _ ht)))
  rw [hu, hV] at hpositive
  exact hpositive.trans_le hdefect

end Tridisk.FreeCoordinate
