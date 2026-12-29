import Tridisk.Foundations.Constants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Canonical angle representatives and their exact rational half-angle
bounds for the balanced-plane probes. -/

namespace Tridisk

open Real

theorem balanced_angle_representative (θ : ℝ) :
    ∃ (v : ℝ) (k : ℤ), v ∈ Set.Icc 0 (π/6) ∧
      (θ = v + (k : ℝ)*(π/3) ∨ θ = -v + (k : ℝ)*(π/3)) := by
  let b := π/3
  have hb : 0 < b := by dsimp [b]; positivity
  let k : ℤ := ⌊θ/b+1/2⌋
  have hk : (k : ℝ) ≤ θ/b+1/2 := Int.floor_le _
  have hk' : θ/b+1/2 < (k : ℝ)+1 := Int.lt_floor_add_one _
  let v := θ-(k : ℝ)*b
  have hv : -(π/6) ≤ v ∧ v ≤ π/6 := by
    have h1 := mul_le_mul_of_nonneg_right hk hb.le
    have h2 := mul_lt_mul_of_pos_right hk' hb
    rw [add_mul, div_mul_cancel₀ _ hb.ne'] at h1 h2
    dsimp [b] at h1 h2
    constructor <;> dsimp [v,b] <;> linarith only [h1,h2]
  by_cases hpos : 0 ≤ v
  · exact ⟨v,k,⟨hpos,hv.2⟩,Or.inl (by dsimp [v,b]; ring)⟩
  · exact ⟨-v,k,⟨by linarith, by linarith [hv.1]⟩,Or.inr (by dsimp [v,b]; ring)⟩

private theorem tan_pi_div_twelve_exact : tan (π/12) = 2-Real.sqrt 3 := by
  let t := π/12
  have ht : 2*t = π/6 := by dsimp [t]; ring
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by dsimp [t]; linarith [pi_pos],
    by dsimp [t]; linarith [pi_pos]⟩
  have hs : 2*sin t*cos t = 1/2 := by rw [← sin_two_mul, ht, sin_pi_div_six]
  have hct : cos (2*t) = sqrt 3/2 := by rw [ht, cos_pi_div_six]
  have hh : 1-2*sin t^2 = sqrt 3/2 := by
    rw [cos_two_mul] at hct
    nlinarith only [hct, sin_sq_add_cos_sq t]
  change tan t = _
  rw [tan_eq_sin_div_cos]
  apply (div_eq_iff hc.ne').mpr
  have hsin : sin t ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hs; norm_num at hs
  apply (mul_right_cancel₀ hsin)
  have he : sin t * cos t = 1/4 := by linarith only [hs]
  nlinarith only [hh,he,show (2-sqrt 3)*cos t*sin t = (2-sqrt 3)*(1/4) by
    rw [mul_assoc,mul_comm (cos t),he]]

theorem balanced_half_angle_bounds (θ ω : ℝ) (hθ : θ ∈ Set.Icc 0 (π/6))
    (hω : ω ∈ Set.Icc 0 (π/2)) :
    cos (θ/2) ≠ 0 ∧ cos (ω/2) ≠ 0 ∧ tan (θ/2) ∈ Set.Icc 0 (9/32) ∧
      tan (ω/2) ∈ Set.Icc 0 1 := by
  have hθo : θ/2 ∈ Set.Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [hθ.1,pi_pos], by linarith [hθ.2,pi_pos]⟩
  have hωo : ω/2 ∈ Set.Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [hω.1,pi_pos], by linarith [hω.2,pi_pos]⟩
  have hzero : (0 : ℝ) ∈ Set.Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hπ12 : π/12 ∈ Set.Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hπ4 : π/4 ∈ Set.Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hm := strictMonoOn_tan.monotoneOn
  refine ⟨(cos_pos_of_mem_Ioo hθo).ne', (cos_pos_of_mem_Ioo hωo).ne', ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · simpa using hm hzero hθo (by linarith [hθ.1] : 0 ≤ θ/2)
  · have h := hm hθo hπ12 (by linarith [hθ.2] : θ/2 ≤ π/12)
    rw [tan_pi_div_twelve_exact] at h
    exact h.trans balancedProbe_angleCap.le
  · simpa using hm hzero hωo (by linarith [hω.1] : 0 ≤ ω/2)
  · simpa [tan_pi_div_four] using hm hωo hπ4 (by linarith [hω.2] : ω/2 ≤ π/4)

end Tridisk
