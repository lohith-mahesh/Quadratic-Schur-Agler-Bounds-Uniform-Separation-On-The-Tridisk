import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Three-node interpolation on symmetric unit-circle points. -/

namespace Tridisk.MixedDegree

open Complex

/-- Unit-circle bounds and a known constant coefficient control the real
radial value via interpolation at zero and a conjugate pair on the circle. -/
theorem norm_quadratic_le_of_conjugate_interpolation (a s x : ℝ) (b d : ℂ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hx₀ : -1 < x) (hx₁ : x < 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + b*z + d*z^2‖ ≤ 1) :
    ‖(a : ℂ) + b*(s : ℂ) + d*(s : ℂ)^2‖ ≤
      a * (1 - 2*s*x + s^2) + s * (Real.sqrt (1 - 2*s*x + s^2) / Real.sqrt (1-x^2)) := by
  let y := Real.sqrt (1-x^2)
  have hn : 0 < 1-x^2 := by
    nlinarith only [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
  have hy : 0 < y := Real.sqrt_pos.2 hn
  have hysq : y^2 = 1-x^2 := Real.sq_sqrt hn.le
  let u : ℂ := ⟨x,y⟩
  let v : ℂ := ⟨x,-y⟩
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x*x + y*y = 1^2
    nlinarith only [hysq]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x*x + (-y)*(-y) = 1^2
    nlinarith only [hysq]
  have hu' := norm_ne_zero_iff.mp (by simpa [hu] : ‖u‖ ≠ 0)
  have hv' := norm_ne_zero_iff.mp (by simpa [hv] : ‖v‖ ≠ 0)
  have hUV : u*v = 1 := by
    apply Complex.ext <;> simp [u,v] <;> nlinarith only [hysq]
  have hud : ‖u-v‖ = 2*y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (x-x)*(x-x)+(y-(-y))*(y-(-y)) = (2*y)^2
    ring
  have hvd : ‖v-u‖ = 2*y := (norm_sub_rev _ _).trans hud
  have huv' := norm_ne_zero_iff.mp (by rw [hud]; positivity : ‖u-v‖ ≠ 0)
  have hvu' := norm_ne_zero_iff.mp (by rw [hvd]; positivity : ‖v-u‖ ≠ 0)
  let R : ℝ := 1 - 2*s*x + s^2
  have huR : ‖(s : ℂ)-u‖^2 = R := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (s-x)*(s-x)+(0-y)*(0-y) = 1-2*s*x+s^2
    nlinarith only [hysq]
  have hvR : ‖(s : ℂ)-v‖^2 = R := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (s-x)*(s-x)+(0-(-y))*(0-(-y)) = 1-2*s*x+s^2
    nlinarith only [hysq]
  have hR : 0 ≤ R := huR ▸ sq_nonneg _
  have hsu : ‖(s : ℂ)-u‖ = Real.sqrt R := by
    rw [← huR, Real.sqrt_sq (norm_nonneg _)]
  have hsv : ‖(s : ℂ)-v‖ = Real.sqrt R := by
    rw [← hvR, Real.sqrt_sq (norm_nonneg _)]
  let p (z : ℂ) := (a : ℂ) + b*z + d*z^2
  let L₀ := ((s : ℂ)-u)*((s : ℂ)-v)/(u*v)
  let L₁ := (s : ℂ)*((s : ℂ)-v)/(u*(u-v))
  let L₂ := (s : ℂ)*((s : ℂ)-u)/(v*(v-u))
  have h₀ : L₀ = (R : ℂ) := by
    dsimp [L₀]
    rw [hUV, div_one]
    apply Complex.ext <;> simp [u,v,R,pow_two] <;> nlinarith only [hysq]
  have h₁ : ‖L₁‖ = s * Real.sqrt R / (2*y) := by
    rw [show L₁ = _ by rfl, norm_div, norm_mul, norm_mul, hu, hud, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hsv]
  have h₂ : ‖L₂‖ = s * Real.sqrt R / (2*y) := by
    rw [show L₂ = _ by rfl, norm_div, norm_mul, norm_mul, hv, hvd, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hsu]
  have he : p (s : ℂ) = L₀*(a : ℂ) + L₁*p u + L₂*p v := by
    dsimp [p,L₀,L₁,L₂]
    field_simp [hu',hv',huv',hvu']
    <;> ring
  calc
    ‖p (s : ℂ)‖ ≤ ‖L₀*(a : ℂ)‖ + ‖L₁*p u‖ + ‖L₂*p v‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ R*a + (s*Real.sqrt R/(2*y)) + (s*Real.sqrt R/(2*y)) := by
      simp only [norm_mul,h₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,
        abs_of_nonneg ha,h₁,h₂]
      gcongr
      · exact mul_le_of_le_one_right (by positivity) (h _ hu)
      · exact mul_le_of_le_one_right (by positivity) (h _ hv)
    _ = _ := by
      change R*a+s*Real.sqrt R/(2*y)+s*Real.sqrt R/(2*y) = a*R+s*(Real.sqrt R/y)
      field_simp [hy.ne']
      <;> ring

end Tridisk.MixedDegree
