import Tridisk.ContactGeometry.LocalSquareGauge

/-! A local continuous choice of phase that makes a nearly positive
square coefficient real. No global square-root branch is needed. -/

namespace Tridisk.ContactGeometry

open scoped Topology

private noncomputable def unitDirection (z : ℂ) := z / (‖z‖ : ℂ)

private noncomputable def halfDirection (z : ℂ) := 1 + star (unitDirection z)

noncomputable def squareGauge (z : ℂ) : ℂ := unitDirection (halfDirection z)

private theorem ofReal_norm_ne_zero {z : ℂ} (h : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)

private theorem unitDirection_norm {z : ℂ} (h : z ≠ 0) : ‖unitDirection z‖ = 1 := by
  rw [unitDirection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]

private theorem unitDirection_mul_conj {z : ℂ} (h : z ≠ 0) :
    unitDirection z * star (unitDirection z) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, unitDirection_norm h, one_pow,
    Complex.ofReal_one]

private theorem unitDirection_continuousAt {z : ℂ} (h : z ≠ 0) :
    ContinuousAt unitDirection z :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt))
    (ofReal_norm_ne_zero h)

private theorem halfDirection_ofReal {s : ℝ} (hs : 0 < s) :
    halfDirection (s : ℂ) = 2 := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp [halfDirection, unitDirection, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hs']
  norm_num

theorem squareGauge_ofReal {s : ℝ} (hs : 0 < s) :
    squareGauge (s : ℂ) = 1 := by
  rw [squareGauge, halfDirection_ofReal hs]
  norm_num [unitDirection]

theorem continuousAt_squareGauge_ofReal {s : ℝ} (hs : 0 < s) :
    ContinuousAt squareGauge (s : ℂ) := by
  have h1 : ContinuousAt halfDirection (s : ℂ) :=
    continuousAt_const.add (continuous_star.continuousAt.comp
      (unitDirection_continuousAt (Complex.ofReal_ne_zero.mpr hs.ne')))
  have h2 : halfDirection (s : ℂ) ≠ 0 := by rw [halfDirection_ofReal hs]; norm_num
  exact (unitDirection_continuousAt h2).comp h1

theorem squareGauge_spec_near_ofReal {s : ℝ} (hs : 0 < s) :
    ∀ᶠ z in 𝓝 (s : ℂ), ‖squareGauge z‖ = 1 ∧ (squareGauge z)^2 * z = (‖z‖ : ℂ) := by
  have hz : ∀ᶠ z in 𝓝 (s : ℂ), z ≠ 0 :=
    continuousAt_id.eventually_ne (by exact Complex.ofReal_ne_zero.mpr hs.ne')
  have h1 : ContinuousAt halfDirection (s : ℂ) :=
    continuousAt_const.add (continuous_star.continuousAt.comp
      (unitDirection_continuousAt (Complex.ofReal_ne_zero.mpr hs.ne')))
  have hw : ∀ᶠ z in 𝓝 (s : ℂ), halfDirection z ≠ 0 :=
    h1.eventually_ne (by rw [halfDirection_ofReal hs]; norm_num)
  filter_upwards [hz,hw] with z hz hw
  refine ⟨unitDirection_norm hw,?_⟩
  have hv : unitDirection z * star (unitDirection z) = 1 := unitDirection_mul_conj hz
  have hnorm : ((‖halfDirection z‖ : ℝ) : ℂ)^2 =
      (1 + star (unitDirection z)) * (1 + unitDirection z) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, halfDirection, map_add,
      map_one, ← Complex.star_def, star_star]
  have hkey : (1+star (unitDirection z))^2 * unitDirection z =
      (1+star (unitDirection z)) * (1+unitDirection z) := by
    calc
      _ = (1+star (unitDirection z)) * (unitDirection z + unitDirection z*star (unitDirection z)) := by ring
      _ = _ := by rw [hv,add_comm (unitDirection z) 1]
  have haux : (squareGauge z)^2 * unitDirection z = 1 := by
    rw [squareGauge, unitDirection, div_pow, div_mul_eq_mul_div, div_eq_iff
      (pow_ne_zero 2 (ofReal_norm_ne_zero hw)), one_mul, hnorm]
    exact hkey
  rw [unitDirection, ← mul_div_assoc, div_eq_iff (ofReal_norm_ne_zero hz), one_mul] at haux
  exact haux

end Tridisk.ContactGeometry
