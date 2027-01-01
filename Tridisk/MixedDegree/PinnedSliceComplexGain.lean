import Tridisk.MixedDegree.PinnedSliceRadialEnclosure

/-! Phasing complex radii and bounding the reversed gain. -/

namespace Tridisk.MixedDegree

/-- Reversed gain at an arbitrary complex radius. -/
noncomputable def pinnedSliceComplexGain (a : ℝ) (b d z : ℂ) : ℝ :=
  ‖(a : ℂ)+b*z+d*z^2‖-a-(1-a)*‖z‖^2

theorem pinnedSliceComplexGain_le_radiusProduct (a : ℝ) (b d : ℂ)
    (ha : 0 ≤ a) (h : ∀ w : ℂ, ‖w‖=1 → ‖d+b*w+(a : ℂ)*w^2‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖≤1) :
    pinnedSliceComplexGain a b d z ≤ ‖z‖*(1-‖z‖)*‖b‖ := by
  by_cases h0 : z=0
  · subst z
    simp [pinnedSliceComplexGain, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  let t := z/(‖z‖ : ℂ)
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have ht : ‖t‖=1 := by
    rw [show t=_ by rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_self hpos.ne']
  have htz : t*(‖z‖ : ℂ)=z := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hr := pinnedSliceRadialGain_le a ‖z‖ (b*t) (d*t^2) ha hpos.le hz
    (norm_pinnedSlice_reversed_phase_le d b a h t ht)
  unfold pinnedSliceRadialGain at hr
  rw [norm_mul,ht,mul_one] at hr
  have he : (a : ℂ)+b*t*(‖z‖ : ℂ)+d*t^2*(‖z‖ : ℂ)^2=(a : ℂ)+b*z+d*z^2 := calc
    _ = (a : ℂ)+b*(t*(‖z‖ : ℂ))+d*(t*(‖z‖ : ℂ))^2 := by ring
    _ = _ := by rw [htz]
  rwa [he] at hr

/-- Unit phase and real radius for any complex point. -/
theorem exists_pinnedSlice_radial_phase (w : ℂ) :
    ∃ u : ℂ, ‖u‖=1 ∧ u*(‖w‖ : ℂ)=w := by
  by_cases h : w=0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr h
  refine ⟨w/(‖w‖ : ℂ),?_,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']

/-- The complex gain is the real radial gain at rephased coefficients. -/
theorem pinnedSliceComplexGain_eq_radial (a : ℝ) (b d w u : ℂ)
    (h : u*(‖w‖ : ℂ)=w) :
    pinnedSliceComplexGain a b d w = pinnedSliceRadialGain a (b*u) (d*u^2) ‖w‖ := by
  unfold pinnedSliceComplexGain pinnedSliceRadialGain
  have hr : (a : ℂ)+(b*u)*(‖w‖ : ℂ)+(d*u^2)*(‖w‖ : ℂ)^2 =
      (a : ℂ)+b*(u*(‖w‖ : ℂ))+d*(u*(‖w‖ : ℂ))^2 := by ring
  rw [hr,h]

end Tridisk.MixedDegree
