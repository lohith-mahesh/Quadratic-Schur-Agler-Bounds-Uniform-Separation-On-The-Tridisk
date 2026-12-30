import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! A norming point of a disk polynomial has a nonnegative real radial slope. -/

namespace Tridisk.ContactGeometry

open Complex Set Filter
open scoped Topology

private theorem diskContact_re_pos (A B : ℂ)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → (1 + B * (w - 1) + A * (w - 1) ^ 2).re ≤ 1) :
    0 ≤ B.re := by
  by_contra! hn
  let t := min (1 / 2 : ℝ) ((-B.re) / (2 * (|A.re| + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hn) (by positivity))
  have ht' : t ≤ 1 / 2 := min_le_left ..
  have hE : t * (2 * (|A.re| + 1)) ≤ -B.re :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hw : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hineq := h ((1 - t : ℝ) : ℂ) hw
  have hcalc : (1 + B * (((1 - t : ℝ) : ℂ) - 1) +
      A * (((1 - t : ℝ) : ℂ) - 1) ^ 2).re =
      1 + t * (-B.re + t * A.re) := by
    simp [pow_two, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, ← Complex.ofReal_sub]
    ring
  rw [hcalc] at hineq
  have hA : -(t * |A.re|) ≤ t * A.re := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht.le
  have hpos : 0 < -B.re + t * A.re := by nlinarith [mul_nonneg ht.le (abs_nonneg A.re)]
  linarith [mul_pos ht hpos]

/-- Angular stationarity and the radial sign at a disk contact, with the
contact and its value both normalized to one. -/
theorem diskContactDerivative (A B : ℂ)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → (1 + B * (w - 1) + A * (w - 1) ^ 2).re ≤ 1) :
    B.im = 0 ∧ 0 ≤ B.re := by
  refine ⟨?_, diskContact_re_pos A B h⟩
  let f (t : ℝ) := -B.im * t + (-B.re - A.re) * t ^ 2 +
      (2 * A.im) * t ^ 3 + A.re * t ^ 4
  have hf0 : f 0 = 0 := by simp [f]
  have hmax : IsLocalMax f 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
      with t ht
    let w : ℂ := ⟨1 - t ^ 2, t⟩
    have hh : t ^ 2 ≤ 1 := by
      have H := (sq_le_sq₀ (abs_nonneg t) zero_le_one).mpr (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
      simpa [sq_abs] using H
    have hw : ‖w‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (1 - t ^ 2) * (1 - t ^ 2) + t*t ≤ (1:ℝ)^2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr hh)]
    have hf : (1 + B * (w - 1) + A * (w - 1) ^ 2).re = 1 + f t := by
      simp [w, f, pow_two, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im]
      ring
    have H := h w hw
    rw [hf] at H
    rw [hf0]
    linarith
  have D : HasDerivAt f (-B.im) 0 := by
    have H₁ := hasDerivAt_id (0 : ℝ)
    convert (((H₁.const_mul (-B.im)).add ((H₁.pow 2).const_mul (-B.re - A.re))).add
      ((H₁.pow 3).const_mul (2 * A.im))).add ((H₁.pow 4).const_mul A.re) using 1 <;>
      norm_num [f, id]
  have he := hmax.deriv_eq_zero
  rw [D.deriv] at he
  linarith

end Tridisk.ContactGeometry
