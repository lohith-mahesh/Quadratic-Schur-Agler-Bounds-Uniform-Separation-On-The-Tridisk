import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! The numerical constant in Ray's coefficient-extraction estimate. -/

namespace Tridisk.Ray

noncomputable def rho (n : ℕ) : ℝ := Real.sqrt (1 - 1 / n)

noncomputable def sigma (n : ℕ) : ℝ := 1 / Real.sqrt n

lemma rho_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rho n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.sqrt_pos.2
  have h : (1 : ℝ) / n < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  exact sub_pos.mpr h

lemma sigma_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sigma n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold sigma
  positivity

theorem rho_sq_add_sigma_sq {n : ℕ} (hn : 2 ≤ n) : rho n ^ 2 + sigma n ^ 2 = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ (1 : ℝ) - 1 / n :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
  unfold rho sigma
  rw [Real.sq_sqrt hr, div_pow, Real.sq_sqrt (by positivity), one_pow]
  ring

theorem exp_neg_half_le_rho_pow {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(1 : ℝ) / 2) ≤ rho n ^ (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hu : (1 : ℝ) - 1 / n = ((n : ℝ) / (n - 1))⁻¹ := by
    field_simp
  have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n) hpos)
  have hquot : (n : ℝ) / (n - 1) - 1 = 1 / (n - 1) := by field_simp
  rw [hquot] at hl
  have hlog : Real.log (rho n) ≥ -(1 / ((n : ℝ) - 1)) / 2 := by
    unfold rho
    rw [Real.log_sqrt ((Real.sqrt_pos.mp (rho_pos hn)).le), hu, Real.log_inv]
    linarith
  rw [← Real.exp_log (pow_pos (rho_pos hn) _), Real.exp_le_exp, Real.log_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm := mul_le_mul_of_nonneg_left hlog hpos.le
  have heq : ((n : ℝ) - 1) * (-(1 / ((n : ℝ) - 1)) / 2) = -(1 : ℝ) / 2 := by
    field_simp
    ring
  linarith

theorem coefficient_gain {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt n / (12 * Real.exp (3 / 2)) ≤
      (1 / (12 * (n : ℝ))) * (n : ℝ) ^ 3 * (sigma n * rho n ^ (n - 1)) ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hs₂ : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsig : (1 / (12 * (n : ℝ))) * (n : ℝ) ^ 3 * sigma n ^ 3 = Real.sqrt n / 12 := by
    unfold sigma
    have hs4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring, hs₂]
    field_simp [hs.ne']
    calc
      (n : ℝ) ^ 3 * 12 = (n : ℝ) * (n : ℝ) ^ 2 * 12 := by ring
      _ = _ := by rw [← hs4]; ring
  rw [mul_pow, ← mul_assoc, hsig]
  have hb := pow_le_pow_left₀ (Real.exp_pos (-(1 : ℝ) / 2)).le (exp_neg_half_le_rho_pow hn) 3
  have heq : Real.sqrt n / (12 * Real.exp (3 / 2)) =
      Real.sqrt n / 12 * Real.exp (-(1 : ℝ) / 2) ^ 3 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    norm_num
    rw [show -(3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Tridisk.Ray

