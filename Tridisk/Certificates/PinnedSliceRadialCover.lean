import Tridisk.Certificates.PinnedSliceRadialBernstein

/-! Certified covers for the radial part of a pinned-slice cell. A piece is
its right endpoint and a rational interpolation parameter. Its left endpoint
comes from the preceding piece, so the checker cannot skip radii. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- A positive-distance monotone radial cover by certified pieces. -/
def pinnedSliceRadialCover (a g β : ℚ) (lo hi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (hi ≤ lo)
  | (upper,h) :: rest =>
      (decide (lo < upper ∧ 0 ≤ h ∧ h < 1) &&
        pinnedSliceRadialCheck a g β h lo upper) &&
      pinnedSliceRadialCover a g β upper hi rest

/-- Any checked radial cover contains a valid polynomial certificate
at every radius in the interval, with a strict lower edge to allow
joining a radial gain bound at that edge. -/
theorem pinnedSliceRadialCover_sound (a g β : ℚ) (lo hi : ℚ) (pieces : List (ℚ × ℚ))
    (hc : pinnedSliceRadialCover a g β lo hi pieces = true) (x : ℝ)
    (hl : (lo : ℝ) < x) (hu : x ≤ (hi : ℝ)) :
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ 0 ≤
      pinnedSliceRadialCapPolynomial (a : ℝ) (g : ℝ) (β : ℝ) h x := by
  induction pieces generalizing lo with
  | nil =>
    have hc' : hi ≤ lo := of_decide_eq_true hc
    exact (not_lt_of_ge (hu.trans (by exact_mod_cast hc'))) hl |>.elim
  | cons row rest ih =>
    obtain ⟨upper,h⟩ := row
    simp only [pinnedSliceRadialCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hlu,hh,hh'⟩,hpoly⟩,hr⟩
    by_cases hxu : x ≤ (upper : ℝ)
    · exact ⟨h,by exact_mod_cast hh,by exact_mod_cast hh',
        pinnedSliceRadialCheck_sound a g β h lo upper x hpoly hl.le hxu hlu⟩
    · exact ih upper hr (lt_of_not_ge hxu)

/-- Recombine a certified radial cover with a gain ceiling valid at low
radii. Outside the certificate band the elementary radius-product bound
suffices. -/
theorem pinnedSliceRadialGain_le_of_checked_cover
    (a₀ g β lo hi : ℚ) (a m : ℝ) (b d : ℂ) (pieces : List (ℚ × ℚ))
    (ha₀ : 0 ≤ (a₀ : ℝ)) (ha : (a₀ : ℝ) ≤ a)
    (hg : (91/400 : ℝ) ≤ (g : ℝ)) (hβ : 0 ≤ (β : ℝ))
    (hc : 0 ≤ (lo : ℝ)) (hhi : (13/20 : ℝ) ≤ (hi : ℝ))
    (hlow : m ≤ (g : ℝ)+(β : ℝ)*(1-(lo : ℝ)^2))
    (hcheck : pinnedSliceRadialCover a₀ g β lo hi pieces = true)
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hm : ∀ x : ℝ, 0 ≤ x → x ≤ (lo : ℝ) → pinnedSliceRadialGain a b d x ≤ m)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    pinnedSliceRadialGain a b d x ≤ (g : ℝ)+(β : ℝ)*(1-x^2) := by
  by_cases hlarge : (13/20 : ℝ) < x
  · have hr := (pinnedSliceRadialGain_le a x b d (ha₀.trans ha) hx hx' htor).trans
      (mul_le_of_le_one_right (mul_nonneg hx (sub_nonneg.mpr hx'))
        (norm_linearCoefficient_le_one_of_torus (a : ℂ) b d htor))
    have he := mul_nonneg (sub_nonneg.mpr hlarge.le) (show 0 ≤ x-7/20 by linarith)
    have hprod : 0 ≤ (β : ℝ)*(1-x^2) := by
      apply mul_nonneg hβ
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by positivity)]
    nlinarith only [hr,he,hg,hprod]
  by_cases hsmall : x ≤ (lo : ℝ)
  · have hsq := (sq_le_sq₀ hx hc).2 hsmall
    exact (hm x hx hsmall).trans (hlow.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hβ) _))
  · obtain ⟨h,hh,hh',hP⟩ := pinnedSliceRadialCover_sound a₀ g β lo hi pieces hcheck x
      (lt_of_not_ge hsmall) ((le_of_not_gt hlarge).trans hhi)
    exact pinnedSliceRadialGain_le_of_squared_cap (a₀ : ℝ) a (g : ℝ) (β : ℝ) h x b d
      ha₀ ha (by linarith only [hg]) hβ hh hh' hx hx' htor hP

end Tridisk.Certificates
