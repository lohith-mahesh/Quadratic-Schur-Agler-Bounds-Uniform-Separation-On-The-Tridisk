import Tridisk.FreeCoordinate.PeakIntervalCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The angular coordinate of a Cayley chart and the inverse bound
needed to turn an angular stationarity enclosure into a rational one. -/

namespace Tridisk.FreeCoordinate

open Set

theorem chart_eq_angular (r : Fin 4) (t : ℝ) :
    chart r t = (turn r : ℂ)*Complex.exp (((2*Real.arctan t : ℝ) : ℂ)*Complex.I) := by
  rw [chart_cartesian,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  congr 1
  have h : 0 < 1+t^2 := by positivity
  have hs : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hh := Real.sq_sqrt h.le
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [two_mul,Real.cos_add,Real.cos_arctan,Real.sin_arctan]
    field_simp [hs,h.ne']
    nlinarith only [hh]
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add]
    rw [two_mul,Real.sin_add,Real.cos_arctan,Real.sin_arctan]
    field_simp [hs,h.ne']

private theorem angular_point_slope {x y : ℝ} (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    y-x ≤ 2*(Real.arctan y-Real.arctan x) := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t => 1/(1+t^2)) hxy
    Real.continuous_arctan.continuousOn (fun t _ => Real.hasDerivAt_arctan t)
  have h1 : -1 ≤ s := hx.trans hs.1.le
  have h2 : s ≤ 1 := hs.2.le.trans hy
  have hh₀ := mul_nonneg (show 0 ≤ 1+s by linarith) (show 0 ≤ 1-s by linarith)
  have hsq : s^2 ≤ 1 := by nlinarith only [hh₀]
  have hp : 0 < 1+s^2 := by positivity
  have hhalf : (1/2 : ℝ) ≤ 1/(1+s^2) := by
    apply (le_div_iff₀ hp).2
    nlinarith only [hsq]
  rw [h] at hhalf
  have hh := (le_div_iff₀ (sub_pos.2 hxy)).1 hhalf
  linarith only [hh]

theorem chart_parameter_distance_le {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |x-y| ≤ |2*Real.arctan x-2*Real.arctan y| := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_of_nonpos (sub_nonpos.2 h.le),abs_of_nonpos (sub_nonpos.2
      (mul_le_mul_of_nonneg_left (Real.arctan_strictMono h).le (by norm_num)))]
    linarith only [angular_point_slope hx.1 hy.2 h]
  · simp
  · rw [abs_of_nonneg (sub_nonneg.2 h.le),abs_of_nonneg (sub_nonneg.2
      (mul_le_mul_of_nonneg_left (Real.arctan_strictMono h).le (by norm_num)))]
    linarith only [angular_point_slope hy.1 hx.2 h]

end Tridisk.FreeCoordinate
