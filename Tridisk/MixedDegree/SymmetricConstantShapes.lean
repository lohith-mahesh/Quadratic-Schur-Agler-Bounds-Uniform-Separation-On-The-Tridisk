import Tridisk.MixedDegree.SymmetricConstantRotation
import Tridisk.Homogeneous.EquilateralScalar

/-! The two conjugate norming shapes behind the small-mean estimate. -/

namespace Tridisk

open scoped ComplexConjugate

noncomputable def symmetricSliceMean (w : ℂ) : ℂ := (2+w)/3
noncomputable def symmetricSliceVariance (w : ℂ) : ℂ := 2*(w-1)^2/9

theorem symmetricSliceMean_conj (w : ℂ) :
    symmetricSliceMean (conj w) = conj (symmetricSliceMean w) := by
  simp [symmetricSliceMean, map_ofNat]

theorem symmetricSliceVariance_conj (w : ℂ) :
    symmetricSliceVariance (conj w) = conj (symmetricSliceVariance w) := by
  simp [symmetricSliceVariance, map_ofNat]

private theorem symmetricSlice_cross (a : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    ((a-2)*(Complex.normSq (symmetricSliceMean w^2)) +
      (a+1)*((symmetricSliceMean w^2).re*(symmetricSliceVariance w).re+
        (symmetricSliceMean w^2).im*(symmetricSliceVariance w).im)) =
      ((a-2)*(5+4*w.re)^2+2*(a+1)*((w.re-1)^2-9*(1-w.re^2)))/81 := by
  have hr := Complex.sq_norm w
  rw [hw,Complex.normSq_apply,one_pow] at hr
  simp [symmetricSliceMean,symmetricSliceVariance,pow_two,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  linear_combination -((a*w.re^2+4*a*w.re+a*w.im^2-5*a-4*w.re-14)/27)*hr

private theorem symmetricSlice_cross_eq_zero :
    let U := symmetricSliceMean equilateralPhase^2
    let V := symmetricSliceVariance equilateralPhase
    (alpha-2)*Complex.normSq U + (alpha+1)*(U.re*V.re+U.im*V.im) = 0 := by
  dsimp only
  rw [symmetricSlice_cross alpha equilateralPhase equilateralPhase_norm]
  have hp : equilateralPhase.re = (Real.sqrt 13-7)/4 := rfl
  rw [hp]
  unfold alpha
  have hs : Real.sqrt 13^2=13 := Real.sq_sqrt (by norm_num)
  linear_combination ((Real.sqrt 13-11)/216)*hs

private theorem symmetricSlice_pair_expansion (U R H K : ℂ)
    (h : U.re*R.re+U.im*R.im = 0) :
    ‖H*U+K*R‖^2+‖H*conj U+K*conj R‖^2 =
      2*(‖H‖^2*‖U‖^2+‖K‖^2*‖R‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination 4*(H.re*K.re+H.im*K.im)*h

/-- One of the two conjugate equilateral shapes has quadratic modulus at
least the sharp multiple of the variance coefficient. -/
theorem symmetricSlice_two_shape_probe (H K : ℂ) :
    ∃ w : ℂ, ‖w‖=1 ∧ (5/12:ℝ) ≤ ‖symmetricSliceMean w‖ ∧
      ‖K‖/gamma ≤ ‖H*symmetricSliceMean w^2+K*symmetricSliceVariance w‖ := by
  let w := equilateralPhase
  let U := symmetricSliceMean w^2
  let V := symmetricSliceVariance w
  let h := (alpha-2)/(alpha+1)
  let R := V+(h:ℂ)*U
  have ha : 0 < alpha+1 := by linarith only [alpha_bounds.1]
  have hw : ‖w‖ = 1 := equilateralPhase_norm
  have hR : U.re*R.re+U.im*R.im=0 := by
    have hh : (alpha-2)*Complex.normSq U+(alpha+1)*(U.re*V.re+U.im*V.im)=0 :=
      symmetricSlice_cross_eq_zero
    dsimp only [R]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    rw [Complex.normSq_apply] at hh
    apply (mul_left_cancel₀ ha.ne' : (alpha+1)*_ = (alpha+1)*0 → _)
    dsimp [h]
    field_simp [ha.ne']
    linear_combination hh
  have hScale : (3*(alpha+1):ℝ) > 0 := by positivity
  have hRE : ((3*(alpha+1):ℝ):ℂ)*R =
      symmetricQuadratic (alpha : ℂ) (-1) 1 1 w := by
    dsimp [R,h,U,V,symmetricSliceMean,symmetricSliceVariance,symmetricQuadratic]
    push_cast
    have hc : (alpha:ℂ)+1 ≠ 0 := by exact_mod_cast ha.ne'
    have h9 : 9+(alpha:ℂ)*9 ≠ 0 := by
      have he : 9+(alpha:ℂ)*9 = 9*((alpha:ℂ)+1) := by ring
      rw [he]; exact mul_ne_zero (by norm_num) hc
    field_simp [hc,h9]
    <;> ring
  have hRnorm : ‖R‖ = 1/gamma := by
    have hh : ‖symmetricQuadratic (alpha : ℂ) (-1) 1 1 w‖ =
        3*(alpha+1)/gamma := by
      apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hScale.le gamma_pos.le)).mp
      rw [Complex.sq_norm]
      exact equilateral_normSq_attains
    rw [← hRE,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hScale] at hh
    apply mul_left_cancel₀ hScale.ne'
    rw [hh]
    ring
  let J := H-(h:ℂ)*K
  have hu : J*U+K*R=H*U+K*V := by dsimp [J,R]; ring
  have hv : J*conj U+K*conj R=H*conj U+K*conj V := by
    simp [J,R]
    ring
  have hsum := symmetricSlice_pair_expansion U R J K hR
  rw [hu,hv,hRnorm] at hsum
  have hs : 2*(‖K‖/gamma)^2 ≤ ‖H*U+K*V‖^2+‖H*conj U+K*conj V‖^2 := by
    rw [hsum]
    have he : (‖K‖/gamma)^2 = ‖K‖^2*(1/gamma)^2 := by ring
    rw [he]
    nlinarith only [mul_nonneg (sq_nonneg ‖J‖) (sq_nonneg ‖U‖)]
  have hl : (5/12:ℝ) ≤ ‖symmetricSliceMean w‖ := by
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hw' := Complex.sq_norm w
    rw [hw,Complex.normSq_apply,one_pow] at hw'
    have hwre : w.re = (Real.sqrt 13-7)/4 := rfl
    simp [symmetricSliceMean,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    nlinarith only [hw',hwre,sqrtThirteen_bounds.1]
  by_cases hle : ‖K‖/gamma ≤ ‖H*U+K*V‖
  · exact ⟨w,hw,hl,hle⟩
  · refine ⟨conj w,by simpa using hw,by simpa [symmetricSliceMean_conj] using hl,?_⟩
    rw [symmetricSliceMean_conj,symmetricSliceVariance_conj,← map_pow]
    by_contra! hn
    have h1 := (sq_lt_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) gamma_pos.le)).2
      (lt_of_not_ge hle)
    have h2 := (sq_lt_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) gamma_pos.le)).2 hn
    linarith only [h1,h2,hs]

/-- The exact scalar lower probe in (4.9), with the linear coefficient of a
norming shape bounded below by 5/12 of the common linear coefficient. -/
theorem symmetricSlice_two_shape_increment (c L H K : ℂ) (S : ℝ)
    (htor : ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ‖c+L*z*symmetricSliceMean w+
        H*z^2*symmetricSliceMean w^2+K*z^2*symmetricSliceVariance w‖ ≤ S) :
    ∃ b : ℝ, (5/12)*‖L‖ ≤ b ∧
      ‖K‖/gamma+symmetricConstant_increment ‖c‖ b ≤ S := by
  obtain ⟨w,hw,hl,hK⟩ := symmetricSlice_two_shape_probe H K
  refine ⟨‖L*symmetricSliceMean w‖, ?_,?_⟩
  · rw [norm_mul,mul_comm (5/12:ℝ)]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg L)
  have hrot := symmetricConstant_norm_rotation_increment
    (H*symmetricSliceMean w^2+K*symmetricSliceVariance w) (L*symmetricSliceMean w) c S
    (fun z hz => by convert htor z w hz hw using 2 <;> ring)
  linarith only [hrot,hK]

/-- Full low-mean bound for the remaining case `‖H‖ ≤ ‖K‖`, with the
strict quantitative gap for nonzero constant or linear coefficients. -/
theorem symmetricConstant_small_envelope (c L H K : ℂ) (S t : ℝ)
    (hHK : ‖H‖ ≤ ‖K‖) (ht : 0 ≤ t) (ht' : t ≤ 1/7)
    (htor : ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 →
      ‖c+L*z*symmetricSliceMean w+
        H*z^2*symmetricSliceMean w^2+K*z^2*symmetricSliceVariance w‖ ≤ S)
    (z : ℂ) (hz : ‖z‖=1) :
    ‖c+L*(t:ℂ)*z+H*(t:ℂ)^2*z^2‖ + ‖K‖*(1-t^2) +
      ‖c‖/50+‖L‖/140 ≤ gamma*S := by
  obtain ⟨b,hb,hprobe⟩ := symmetricSlice_two_shape_increment c L H K S htor
  have hm := symmetricConstant_small_mean_gap ‖K‖ ‖H‖ ‖c‖ ‖L‖ b S t
    (norm_nonneg _) hHK (norm_nonneg _) (norm_nonneg _) hb ht ht' hprobe
  have hn : ‖c+L*(t:ℂ)*z+H*(t:ℂ)^2*z^2‖ ≤ ‖c‖+‖L‖*t+‖H‖*t^2 := by
    refine (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _ |>.trans ?_)
    simp only [norm_mul,norm_pow,hz,mul_one,one_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact le_rfl
  linarith only [hm,hn]

end Tridisk
