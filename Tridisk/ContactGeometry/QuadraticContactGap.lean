import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strictly positive homogeneous quadratic form dominates squared norm
uniformly. Cubic errors preserve the local quadratic gap. -/

namespace Tridisk.ContactGeometry

open Filter Set
open scoped Topology

/-- Compactness of the unit sphere upgrades positivity off zero to a uniform
quadratic lower bound. -/
theorem homogeneousQuadratic_uniform_positive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : E → ℝ) (hQ : Continuous Q)
    (hScale : ∀ t : ℝ, ∀ v, Q (t•v)=t^2*Q v)
    (hPos : ∀ v≠0, 0<Q v) (hSphere : (Metric.sphere (0:E) 1).Nonempty) :
    ∃ c : ℝ, 0<c ∧ ∀ v, c*‖v‖^2≤Q v := by
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hSphere hQ.continuousOn
  have hw' : ‖w‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  have hw0 : w≠0 := by intro h; simp [h] at hw'
  refine ⟨Q w,hPos w hw0,fun v => ?_⟩
  by_cases hv : v=0
  · subst v
    have hz := hScale 0 (0:E)
    simpa using hz.symm.le
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hunit : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hvu : (‖v‖:ℝ)•u=v := by
    dsimp [u]
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hu := hm (show u ∈ Metric.sphere (0:E) 1 by simpa [Metric.mem_sphere, dist_zero_right])
  calc
    Q w*‖v‖^2 ≤ ‖v‖^2*Q u := by
      rw [mul_comm (Q w)]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = Q v := by rw [← hScale,hvu]

/-- A cubic error cannot close a strictly positive quadratic gap at the
origin. -/
theorem quadratic_gap_of_cubic_error {E : Type*} [NormedAddCommGroup E]
    (gap : E → ℝ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (h : ∀ v : E, ‖v‖≤1 → c*‖v‖^2≤gap v+C*‖v‖^3) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ v in 𝓝 (0:E), d*‖v‖^2≤gap v := by
  let r := min 1 (c/(2*(C+1)))
  have hr : 0<r := lt_min (by norm_num) (by positivity)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with v hv
  have hvn : ‖v‖<r := by simpa [Metric.mem_ball,dist_zero_right] using hv
  have hsmall : ‖v‖≤1 := hvn.le.trans (min_le_left _ _)
  have hb : ‖v‖≤c/(2*(C+1)) := hvn.le.trans (min_le_right _ _)
  have hmul := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp hb
  have hCn : C*‖v‖≤c/2 := by nlinarith [norm_nonneg v]
  have herror : C*‖v‖^3≤(c/2)*‖v‖^2 := calc
    _ = (C*‖v‖)*‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCn (sq_nonneg _)
  linarith only [h v hsmall,herror]

end Tridisk.ContactGeometry
