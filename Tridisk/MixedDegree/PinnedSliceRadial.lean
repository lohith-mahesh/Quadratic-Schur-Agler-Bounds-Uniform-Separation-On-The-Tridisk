import Tridisk.MixedDegree.PinnedSliceInterpolation

/-! The exterior radial estimates used by the uniform pinned-slice bound. -/

namespace Tridisk.MixedDegree

open Complex

/-- Exterior gain of the reversed polynomial at a real radius. -/
noncomputable def pinnedSliceRadialGain (a : ℝ) (b d : ℂ) (s : ℝ) : ℝ :=
  ‖(a : ℂ) + b*(s : ℂ) + d*(s : ℂ)^2‖ - a - (1-a)*s^2

theorem norm_linearCoefficient_le_one_of_torus (a b d : ℂ)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖a + b*z + d*z^2‖ ≤ 1) :
    ‖b‖ ≤ 1 := by
  have hp := hpp 1 (by simp)
  have hm := hpp (-1) (by simp)
  have he : a+b*(1:ℂ)+d*1^2-(a+b*(-1)+d*(-1)^2) = (2:ℂ)*b := by ring
  have hh := norm_sub_le (a+b*(1:ℂ)+d*1^2) (a+b*(-1)+d*(-1)^2)
  rw [he, norm_mul, Complex.norm_ofNat] at hh
  linarith only [hh,hp,hm]

theorem pinnedSliceRadialGain_le (a s : ℝ) (b d : ℂ) (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + b*z + d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d s ≤ s * (1-s) * ‖b‖ := by
  have h0 : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1+s by positivity)]
  have h1 : 0 ≤ s-s^2 := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs')]
  have h2 : 0 ≤ s^2 := sq_nonneg _
  let Q := (a : ℂ)+b+d
  have hQ : ‖Q‖ ≤ 1 := by simpa [Q] using hpp 1 (by simp)
  have hb : ‖(a : ℂ) + b*(s : ℂ) + d*(s : ℂ)^2‖ ≤
      (1-s^2)*a+(s-s^2)*‖b‖+s^2 := calc
    _ = ‖((1-s^2 : ℝ) : ℂ)*(a : ℂ) + ((s-s^2 : ℝ) : ℂ)*b + ((s^2 : ℝ) : ℂ)*Q‖ := by
      congr 1
      dsimp [Q]
      push_cast
      ring
    _ ≤ ‖((1-s^2 : ℝ) : ℂ)*(a : ℂ)‖ + ‖((s-s^2 : ℝ) : ℂ)*b‖ + ‖((s^2 : ℝ) : ℂ)*Q‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (1-s^2)*a+(s-s^2)*‖b‖+s^2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg ha]
      linarith only [mul_le_mul_of_nonneg_left hQ h2]
  unfold pinnedSliceRadialGain
  linarith only [hb, show (s-s^2)*‖b‖ = s*(1-s)*‖b‖ by ring]

/-- The exact rationalized three-node estimate, with the parameter (h)
free to be chosen independently in each subinterval of radii. -/
theorem pinnedSliceRadialGain_le_interpolation (a s h : ℝ) (b d : ℂ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s < 1) (hh : 0 < h) (hh' : h < 1)
    (hpp : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + b*z + d*z^2‖ ≤ 1) :
    let v := h^2/(1-h^2)
    pinnedSliceRadialGain a b d s ≤
      s*(1-s)*(1 - 2*h*a*(1+s)/(1+h*s) + (1+s)*v/(1+Real.sqrt (1+v*(1-s^2)))) := by
  dsimp only
  let x := (s+h)/(1+h*s)
  let v := h^2/(1-h^2)
  have hsh : 0 < 1+h*s := by positivity
  have hh2 : 0 < 1-h^2 := by
    nlinarith only [mul_pos (show 0 < 1-h by linarith) (show 0 < 1+h by positivity)]
  have hs2 : 0 < 1-s^2 := by
    nlinarith only [mul_pos (show 0 < 1-s by linarith) (show 0 < 1+s by positivity)]
  have hx : 0 < x := div_pos (by positivity) hsh
  have hx' : x < 1 := by
    apply (div_lt_iff₀ hsh).2
    nlinarith only [mul_pos (show 0 < 1-h by linarith) (show 0 < 1-s by linarith)]
  have hx2 : 0 < 1-x^2 := by
    nlinarith only [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by positivity)]
  let R := 1 - 2*s*x+s^2
  have hR : R = (1-s^2)*(1-h*s)/(1+h*s) := by
    dsimp [R,x]
    field_simp [hsh.ne']
    <;> ring
  have hR0 : 0 ≤ R := by
    rw [hR]
    apply div_nonneg _ hsh.le
    have hhs : h*s ≤ 1 := mul_le_one₀ hh'.le hs hs'.le
    exact mul_nonneg hs2.le (sub_nonneg.mpr hhs)
  have hv : 0 ≤ v := div_nonneg (sq_nonneg _) hh2.le
  have hRatio : R/(1-x^2) = 1+v*(1-s^2) := by
    apply (div_eq_iff hx2.ne').2
    rw [hR]
    dsimp [x,v]
    field_simp [hsh.ne',hh2.ne']
    <;> ring
  have hRat := norm_quadratic_le_of_conjugate_interpolation a s x b d ha hs (by linarith) hx' hpp
  change ‖(a : ℂ) + b*(s : ℂ) + d*(s : ℂ)^2‖ ≤ a*R+s*(Real.sqrt R/Real.sqrt (1-x^2)) at hRat
  rw [← Real.sqrt_div hR0, hRatio] at hRat
  let K := Real.sqrt (1+v*(1-s^2))
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hKsq : K^2 = 1+v*(1-s^2) := Real.sq_sqrt (by positivity)
  have hKr : K-1 = v*(1-s^2)/(1+K) := by
    apply (eq_div_iff (show 1+K ≠ 0 by positivity)).2
    nlinarith only [hKsq]
  have hR' : R-(1-s^2) = -(2*h*s*(1-s^2)/(1+h*s)) := by
    rw [hR]
    field_simp [hsh.ne']
    <;> ring
  have he : a*R+s*K-a-(1-a)*s^2 =
      s*(1-s)*(1 - 2*h*a*(1+s)/(1+h*s) + (1+s)*v/(1+K)) := calc
    _ = a*(R-(1-s^2))+s*(K-1)+s*(1-s) := by ring
    _ = _ := by
      rw [hR',hKr]
      ring
  change pinnedSliceRadialGain a b d s ≤
      s*(1-s)*(1 - 2*h*a*(1+s)/(1+h*s) + (1+s)*v/(1+K))
  rw [← he]
  unfold pinnedSliceRadialGain
  exact sub_le_sub_right (sub_le_sub_right hRat _) _

end Tridisk.MixedDegree
