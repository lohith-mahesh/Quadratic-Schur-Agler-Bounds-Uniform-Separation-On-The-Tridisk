import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-! Boundary averaging at the centre of the unit disk. -/

namespace Tridisk

open Complex MeasureTheory Set
open scoped ComplexConjugate Interval Topology

abbrev UnitDisk := Metric.closedBall (0 : ℂ) 1
abbrev UnitCircle := Metric.sphere (0 : ℂ) 1

noncomputable def boundaryAverage (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 1 θ)

theorem mem_unitDisk_iff (z : ℂ) : z ∈ UnitDisk ↔ ‖z‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]

theorem mem_unitCircle_iff (z : ℂ) : z ∈ UnitCircle ↔ ‖z‖ = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]

private theorem circleMap_mem (θ : ℝ) : circleMap 0 1 θ ∈ UnitCircle := by
  exact (mem_unitCircle_iff _).2 (by rw [norm_circleMap_zero]; norm_num)

theorem boundaryAverage_congr {f g : ℂ → ℂ} (h : EqOn f g UnitCircle) :
    boundaryAverage f = boundaryAverage g := by
  unfold boundaryAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact h (circleMap_mem θ)

private theorem boundaryAverage_integrable {f : ℂ → ℂ} (hf : ContinuousOn f UnitCircle) :
    IntervalIntegrable (fun θ : ℝ => f (circleMap 0 1 θ)) volume 0 (2 * Real.pi) :=
  (hf.comp_continuous (continuous_circleMap _ _) circleMap_mem).intervalIntegrable _ _

theorem boundaryAverage_sub {f g : ℂ → ℂ} (hf : ContinuousOn f UnitCircle)
    (hg : ContinuousOn g UnitCircle) :
    boundaryAverage (fun z => f z - g z) = boundaryAverage f - boundaryAverage g := by
  simp only [boundaryAverage, intervalIntegral.integral_sub (boundaryAverage_integrable hf)
    (boundaryAverage_integrable hg), smul_sub]

theorem boundaryAverage_conj {f : ℂ → ℂ} (hf : ContinuousOn f UnitCircle) :
    boundaryAverage (fun z => conj (f z)) = conj (boundaryAverage f) := by
  have h := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (boundaryAverage_integrable hf)
  change (∫ θ in (0 : ℝ)..2 * Real.pi, conj (f (circleMap 0 1 θ))) =
    conj (∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 1 θ)) at h
  simp only [boundaryAverage, h, Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem boundaryAverage_re {f : ℂ → ℂ} (hf : ContinuousOn f UnitCircle) :
    (boundaryAverage f).re =
      (2 * Real.pi : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (f (circleMap 0 1 θ)).re := by
  have h := reCLM.intervalIntegral_comp_comm (boundaryAverage_integrable hf)
  change (∫ θ in (0 : ℝ)..2 * Real.pi, (f (circleMap 0 1 θ)).re) =
    (∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 1 θ)).re at h
  rw [boundaryAverage, Complex.smul_re, h]
  rfl

theorem boundaryAverage_norm_le {f g : ℂ → ℂ}
    (hf : ContinuousOn f UnitCircle) (hg : ContinuousOn g UnitCircle)
    (h : ∀ z ∈ UnitCircle, ‖f z‖ ≤ (g z).re) :
    ‖boundaryAverage f‖ ≤ (boundaryAverage g).re := by
  rw [boundaryAverage_re hg, boundaryAverage, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (boundaryAverage_integrable hf).norm
    (((continuous_re.comp_continuousOn hg).comp_continuous (continuous_circleMap _ _)
      circleMap_mem).intervalIntegrable _ _) ?_
  intro θ _
  exact h _ (circleMap_mem θ)

theorem boundaryAverage_of_differentiableOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UnitDisk) :
    boundaryAverage f = f 0 := by
  have hC : DiffContOnCl ℂ f (Metric.ball 0 1) := hf.diffContOnCl_ball Subset.rfl
  have H := hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
  rw [circleIntegral] at H
  simp only [deriv_circleMap, sub_zero, smul_smul] at H
  have hI : (∫ θ in (0 : ℝ)..2 * Real.pi,
      (circleMap 0 1 θ * I * (circleMap 0 1 θ)⁻¹) • f (circleMap 0 1 θ)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, I • f (circleMap 0 1 θ) := by
    apply intervalIntegral.integral_congr
    intro θ _
    have hn : circleMap 0 1 θ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_circleMap_zero]
      norm_num
    dsimp only
    rw [mul_right_comm _ I _, mul_inv_cancel₀ hn, one_mul]
  rw [hI, intervalIntegral.integral_smul, smul_smul] at H
  rw [boundaryAverage, Complex.real_smul, ← H]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, I_ne_zero]

end Tridisk
