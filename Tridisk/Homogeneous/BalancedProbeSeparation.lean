import Tridisk.Homogeneous.BalancedPlaneEdges

/-! Opposite singleton probes exploit the span of the three real cosine
coordinates. The common nuisance parameter cancels exactly. -/

namespace Tridisk

open ComplexConjugate

/-- The imaginary separation of the two opposite-sign centers bounds at
least one distance from an arbitrary common center. -/
theorem balanced_opposite_centers_bound (A B c s tmin tmax S : ℝ) (w : ℂ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : 3/2 ≤ tmax-tmin)
    (hp : ‖w + ((A:ℂ) + (B:ℂ)*Complex.I) * ((c:ℂ) - (tmin:ℂ)*(s:ℂ)*Complex.I)‖ ≤ S)
    (hm : ‖w + ((A:ℂ) - (B:ℂ)*Complex.I) * ((c:ℂ) - (tmax:ℂ)*(s:ℂ)*Complex.I)‖ ≤ S) :
    B*c + (3*A/4)*s ≤ S := by
  let p := ((A:ℂ) + (B:ℂ)*Complex.I) * ((c:ℂ) - (tmin:ℂ)*(s:ℂ)*Complex.I)
  let m := ((A:ℂ) - (B:ℂ)*Complex.I) * ((c:ℂ) - (tmax:ℂ)*(s:ℂ)*Complex.I)
  have hD : (p-m).im = 2*B*c + A*(tmax-tmin)*s := by
    simp only [p, m, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hdiff : ‖p-m‖ ≤ 2*S := by
    have hh := norm_sub_le (w+p) (w+m)
    rw [show w+p-(w+m) = p-m by ring] at hh
    linarith only [hh,hp,hm]
  have h := (le_abs_self (p-m).im).trans ((Complex.abs_im_le_norm (p-m)).trans hdiff)
  have hspan := mul_le_mul_of_nonneg_right ht (mul_nonneg hA hs)
  rw [hD] at h
  nlinarith only [h,hspan]

/-- For a leading basis angle in the canonical sector, the two extreme
cosine coordinates are separated by at least 3/2. -/
theorem balanced_canonical_cosine_span {c s : ℝ} (hc : 1/2 ≤ c) (hs : 0 ≤ s)
    (hu : c^2+s^2 = 1) :
    3/2 ≤ (3/2)*c+(Real.sqrt 3/2)*s := by
  have hc1 : c ≤ 1 := by nlinarith only [hu,sq_nonneg s]
  have h₁ : 0 ≤ 1-c := sub_nonneg.mpr hc1
  have hq : 3*(1-c)^2 ≤ s^2 := by
    nlinarith only [hu, mul_nonneg h₁ (show 0 ≤ 4*c-2 by linarith)]
  have h₀ : 0 ≤ Real.sqrt 3 * (1-c) := mul_nonneg (Real.sqrt_nonneg _) h₁
  have hd : Real.sqrt 3 * (1-c) ≤ s := by
    apply (sq_le_sq₀ h₀ hs).mp
    rwa [mul_pow,Real.sq_sqrt (by norm_num)]
  have hh := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 3)
  have he : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_assoc, he] at hh
  linarith

end Tridisk
