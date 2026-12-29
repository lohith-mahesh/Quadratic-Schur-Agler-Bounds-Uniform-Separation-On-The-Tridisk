import Tridisk.Homogeneous.BalancedZeroPhase
import Tridisk.Homogeneous.BalancedPlaneEdges

/-! Exact real part and sign of the normalized singleton probe. -/

namespace Tridisk.Certificates.BalancedPlane

open ComplexConjugate

private noncomputable def w : ℂ := equilateralPhase

noncomputable def singletonCenter : ℂ := 2 * ((w - 1) / (w + 2)) ^ 2

private theorem w_parts : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq w
  rw [show ‖w‖ = 1 from equilateralPhase_norm, one_pow, Complex.normSq_apply] at h
  nlinarith

private theorem w_re_bounds : -85/100 ≤ w.re ∧ w.re ≤ -84/100 := by
  change -85/100 ≤ (Real.sqrt 13-7)/4 ∧ (Real.sqrt 13-7)/4 ≤ -84/100
  constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]

private theorem w_im_pos : 0 < w.im := by
  change 0 < Real.sqrt (1 - ((Real.sqrt 13-7)/4)^2)
  apply Real.sqrt_pos.mpr
  have h := w_re_bounds
  change -85/100 ≤ (Real.sqrt 13-7)/4 ∧ (Real.sqrt 13-7)/4 ≤ -84/100 at h
  nlinarith only [h.1, mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

private theorem singleton_denominator :
    (w+2) * conj (w+2) = ((5+4*w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    nlinarith only [w_parts]
  · simp [Complex.mul_im, Complex.add_re, Complex.add_im]
    ring

private theorem singleton_ratio :
    (w - 1) / (w + 2) =
      (((w.re-1 : ℝ) : ℂ) + ((3*w.im : ℝ) : ℂ) * Complex.I) / ((5+4*w.re : ℝ) : ℂ) := by
  have hp : 0 < 5+4*w.re := by linarith [w_re_bounds.1]
  have hd : w+2 ≠ 0 := by
    intro h
    have hh := singleton_denominator
    rw [h, zero_mul] at hh
    exact (Complex.ofReal_ne_zero.mpr hp.ne') hh.symm
  have hN : (w-1) * conj (w+2) = (((w.re-1 : ℝ) : ℂ) + ((3*w.im : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      nlinarith only [w_parts]
    · simp [Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
  apply (div_eq_div_iff hd (Complex.ofReal_ne_zero.mpr hp.ne')).mpr
  rw [← singleton_denominator, ← hN]
  ring

private theorem singletonCenter_components :
    singletonCenter.re = 2*((w.re-1)^2-9*w.im^2)/(5+4*w.re)^2 ∧
    singletonCenter.im = 12*(w.re-1)*w.im/(5+4*w.re)^2 := by
  rw [singletonCenter, singleton_ratio]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  have hd : 5 + 4*w.re ≠ 0 := by linarith [w_re_bounds.1]
  constructor <;> field_simp [hd] <;> ring

theorem singletonCenter_real : singletonCenter.re = -lambdaStar := by
  rw [singletonCenter_components.1, lambdaStar_formula]
  have he : (w.re-1)^2-9*w.im^2 = 10*w.re^2-2*w.re-8 := by nlinarith only [w_parts]
  rw [he]
  change 2*(10*((Real.sqrt 13-7)/4)^2-2*((Real.sqrt 13-7)/4)-8)/
    (5+4*((Real.sqrt 13-7)/4))^2 = -((Real.sqrt 13-11)/(Real.sqrt 13+7))
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hh : 5 + 4*((Real.sqrt 13-7)/4) ≠ 0 := by linarith [sqrtThirteen_bounds.1]
  have hs7 : Real.sqrt 13+7 ≠ 0 := by linarith [Real.sqrt_nonneg 13]
  rw [← neg_div]
  apply (div_eq_div_iff (pow_ne_zero 2 hh) hs7).mpr
  linear_combination (9*(Real.sqrt 13 - 11)/4) * hs

theorem singletonCenter_im_neg : singletonCenter.im < 0 := by
  rw [singletonCenter_components.2]
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_neg_of_pos (by linarith [w_re_bounds.2]) w_im_pos
  · exact sq_pos_of_ne_zero (by linarith [w_re_bounds.1])

theorem singletonCenter_norm_lt_five : ‖singletonCenter‖ < 5 := by
  have hp : 0 < 5+4*w.re := by linarith [w_re_bounds.1]
  have hden : ‖w+2‖^2 = 5+4*w.re := by
    have H := congrArg Complex.re singleton_denominator
    simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using H
  have hnum : ‖w-1‖^2 = 2-2*w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    nlinarith only [w_parts]
  rw [singletonCenter, norm_mul, norm_pow, norm_div, div_pow, hden, hnum]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num, ← mul_div_assoc, div_lt_iff₀ hp]
  linarith [w_re_bounds.1]

theorem singletonCenter_smallPhase_ratio :
    (-singletonCenter.im)/16 < 3*singletonCenter.re/4 := by
  have hi := (Complex.abs_im_le_norm singletonCenter).trans_lt singletonCenter_norm_lt_five
  have hpos : 2/3 < singletonCenter.re := by
    rw [singletonCenter_real, lambdaStar_formula, ← neg_div, lt_div_iff₀ (by linarith [Real.sqrt_nonneg 13])]
    linarith [sqrtThirteen_bounds.2]
  linarith [neg_le_abs singletonCenter.im]

private noncomputable def singletonPoint : Torus 3 :=
  ⟨![w, 1, 1], fun j => by fin_cases j <;> simp [w, equilateralPhase_norm]⟩

private noncomputable def conjugateSingletonPoint : Torus 3 :=
  ⟨fun j => conj (singletonPoint.val j), fun j => by
    rw [Complex.norm_conj, singletonPoint.property]⟩

private theorem singletonValue (r : ℝ) (l : ℂ) :
    F r 0 singletonPoint.val + l*V singletonPoint.val =
      (l+singletonCenter) * V singletonPoint.val := by
  rw [F_zero_phase]
  change (1/3 : ℂ)*(w^2+1^2+1^2) - (1/9 : ℂ)*(w+(1+1))^2 +
      l*((1/9 : ℂ)*(w+(1+1))^2) =
      (l+singletonCenter)*((1/9 : ℂ)*(w+(1+1))^2)
  rw [show (1+1 : ℂ) = 2 by norm_num]
  unfold singletonCenter
  have hwp : w+2 ≠ 0 := by
    intro h
    have H := singleton_denominator
    rw [h, zero_mul] at H
    exact (Complex.ofReal_ne_zero.mpr (by linarith [w_re_bounds.1] : 5+4*w.re ≠ 0)) H.symm
  field_simp [hwp]
  ring

private theorem conjugateSingletonValue (r : ℝ) (l : ℂ) :
    F r 0 conjugateSingletonPoint.val + l*V conjugateSingletonPoint.val =
      (l+conj singletonCenter) * conj (V singletonPoint.val) := by
  have hV : V conjugateSingletonPoint.val = conj (V singletonPoint.val) := by
    simp [V, conjugateSingletonPoint, Complex.conj_ofNat]
  have hF : F r 0 conjugateSingletonPoint.val = conj (F r 0 singletonPoint.val) := by
    rw [F_zero_phase, F_zero_phase, hV]
    simp [conjugateSingletonPoint, Complex.conj_ofNat]
  have h := congrArg conj (singletonValue r (conj l))
  simpa [hF, hV] using h

private theorem singletonV_norm_pos : 0 < ‖V singletonPoint.val‖ := by
  have h : w+2 ≠ 0 := by
    intro h
    have H := singleton_denominator
    rw [h, zero_mul] at H
    exact (Complex.ofReal_ne_zero.mpr (by linarith [w_re_bounds.1] : 5+4*w.re ≠ 0)) H.symm
  rw [norm_pos_iff]
  change (1/9 : ℂ) * (w+(1+1))^2 ≠ 0
  rw [show (1+1 : ℂ) = 2 by norm_num]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)

private theorem center_add_lambdaStar :
    (lambdaStar : ℂ) + singletonCenter = (singletonCenter.im : ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.mul_re, singletonCenter_real]
  · simp [Complex.mul_im]

theorem singleton_norming_radius :
    ‖V singletonPoint.val‖ * (-singletonCenter.im) = rho := by
  have h := singletonValue 0 (lambdaStar : ℂ)
  rw [F_zero_phase_equilateral, center_add_lambdaStar] at h
  have hpos : 0 < 3 * (alpha + 1) := by linarith [alpha_bounds.1]
  have hsa : ‖symmetricQuadratic (alpha : ℂ) (-1) w 1 1‖ = 3*(alpha+1)/gamma := by
    have he : symmetricQuadratic (alpha : ℂ) (-1) w 1 1 =
        symmetricQuadratic (alpha : ℂ) (-1) 1 1 equilateralPhase := by
      unfold w symmetricQuadratic
      ring
    rw [he]
    apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hpos.le gamma_pos.le)).mp
    exact (Complex.sq_norm _).trans equilateral_normSq_attains
  have hx (j : Fin 3) : singletonPoint.val j = ![w, 1, 1] j := rfl
  have H := congrArg norm h
  change ‖((1 / (3*(alpha+1)) : ℝ) : ℂ) *
      symmetricQuadratic (alpha : ℂ) (-1) w 1 1‖ =
    ‖(singletonCenter.im : ℂ)*Complex.I*V singletonPoint.val‖ at H
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at H
  rw [abs_of_pos (one_div_pos.mpr hpos), abs_of_neg singletonCenter_im_neg, hsa] at H
  have he : (1 / (3*(alpha+1))) * (3*(alpha+1)/gamma) = rho := by
    unfold rho
    field_simp [hpos.ne',gamma_pos.ne']
  rw [he, mul_comm] at H
  exact H.symm

theorem singleton_norming_radius_explicit :
    ‖(1/9 : ℂ)*(equilateralPhase+2)^2‖ * (-singletonCenter.im) = rho := by
  have h := singleton_norming_radius
  change ‖(1/9 : ℂ)*(equilateralPhase+(1+1))^2‖ * (-singletonCenter.im) = rho at h
  rw [show (1+1 : ℂ) = 2 by norm_num] at h
  exact h

/-- Both conjugate probes can remain at or below the threshold in the
zero-separation case only at the distinguished coefficient. -/
theorem zero_phase_forces_lambdaStar (r : ℝ) (lambda : ℂ)
    (hn : ∀ z : Torus 3, ‖F r 0 z.val + lambda * V z.val‖ ≤ rho) :
    lambda = (lambdaStar : ℂ) := by
  let B := -singletonCenter.im
  have hB : 0 < B := neg_pos.mpr singletonCenter_im_neg
  have hC : singletonCenter = -(lambdaStar : ℂ) - (B : ℂ)*Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re, singletonCenter_real]
    · simp [Complex.mul_im, B]
  have hCb : conj singletonCenter = -(lambdaStar : ℂ) + (B : ℂ)*Complex.I := by
    rw [hC]
    simp
  have H := hn singletonPoint
  have H' := hn conjugateSingletonPoint
  rw [singletonValue, norm_mul, hC, ← singleton_norming_radius, mul_comm ‖V singletonPoint.val‖] at H
  rw [conjugateSingletonValue, norm_mul, Complex.norm_conj, hCb,
    ← singleton_norming_radius, mul_comm ‖V singletonPoint.val‖] at H'
  have hm := le_of_mul_le_mul_right H singletonV_norm_pos
  have hp := le_of_mul_le_mul_right H' singletonV_norm_pos
  apply balanced_rigidity (B := B)
  · apply (sq_le_sq₀ (norm_nonneg _) hB.le).mpr
    convert hp using 1 <;> ring
  · apply (sq_le_sq₀ (norm_nonneg _) hB.le).mpr
    convert hm using 1 <;> ring

end Tridisk.Certificates.BalancedPlane
