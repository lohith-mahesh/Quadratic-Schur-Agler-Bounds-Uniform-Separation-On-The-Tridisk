import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Complex.Order

/-!
# The quantitative slack used by the wrapped spectral grids

A strictly feasible diagonal metric leaves a uniform margin after a cyclic
perturbation. The form estimate uses only the entry bound on the metric.
-/

namespace Tridisk.FiniteMoments

open scoped BigOperators

/-- A geometric diagonal on the tridisk box has every entry at least 1/64. -/
theorem boxDiagonal_ge (m k : ℕ) (hm : 2 ≤ m) (hk : k ≤ 3 * (m - 1)) :
    (1 / 64 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ k := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmP : (0 : ℝ) < m := by linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 :=
    by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega))
  let a : ℝ := 1 - 1 / (m : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    have hdiv : (1 : ℝ) / (m : ℝ) < 1 :=
      (div_lt_iff₀ hmP).2 (by simpa using (show (1 : ℝ) < m by linarith))
    linarith
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hm₁ : (m : ℝ) - 1 ≠ 0 := by linarith
  have hfrac : a = ((m : ℝ) - 1) / (m : ℝ) := by
    dsimp [a]
    field_simp [hmP.ne']
  have hrec : a⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
    rw [hfrac, inv_div]
    field_simp [hm₁]
  have hA : (a⁻¹) ^ (m - 1) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / ((m : ℝ) - 1))
    rw [add_comm] at h
    calc
      (a⁻¹) ^ (m - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) ^ (m - 1) := by
        exact pow_le_pow_left₀ (by positivity) (hrec ▸ h) _
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul, hcast]
        congr 1
        simpa only [mul_one_div] using div_self hm₁
  have hB : (a⁻¹) ^ (m - 1) ≤ 4 := hA.trans (by linarith [Real.exp_one_lt_d9])
  have hC : (4 : ℝ)⁻¹ ≤ a ^ (m - 1) := by
    rw [inv_pow] at hB
    exact (inv_le_comm₀ (by positivity) (by positivity)).mp hB
  calc
    (1 / 64 : ℝ) = ((4 : ℝ)⁻¹)^3 := by norm_num
    _ ≤ (a ^ (m - 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hC _
    _ = a ^ (3 * (m - 1)) := by rw [mul_comm, pow_mul]
    _ ≤ a ^ k := pow_le_pow_of_le_one ha.le ha₁ hk

/-- The scaled geometric metric has the right margin for all wrapped shifts. -/
theorem wrapSlack (m : ℕ) (hm : 0 < m) (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (2 * w + w^2) * (m : ℝ)^3 ≤
      (256 * (m : ℝ)^4 * w) / (64 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hww : w^2 ≤ w := by nlinarith [mul_nonneg hw₀ (show 0 ≤ 1-w by linarith)]
  rw [le_div_iff₀ (by positivity)]
  calc
    (2*w + w^2) * (m : ℝ)^3 * (64 * (m : ℝ))
      ≤ (3*w) * (m : ℝ)^3 * (64 * (m : ℝ)) := by gcongr; linarith
    _ ≤ 256 * (m : ℝ)^4 * w := by
      have h : 0 ≤ (m : ℝ)^4 * w := by positivity
      calc
        _ = 192 * ((m : ℝ)^4 * w) := by ring
        _ ≤ 256 * ((m : ℝ)^4 * w) := by linarith
        _ = _ := by ring

end Tridisk.FiniteMoments
