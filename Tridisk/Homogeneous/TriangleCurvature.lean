import Tridisk.Foundations.Constants
import Mathlib.Analysis.Convex.Deriv

/-! The analytic implication of the two curvature bounds in §3. The
positive slope at the right boundary of the inner interval, and negative
slope at its left boundary, suffice to reduce all minima to that interval. -/

namespace Tridisk

open Set

private theorem tangent_lower {D : Set ℝ} {f : ℝ → ℝ} {x y b : ℝ}
    (hc : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hd : HasDerivAt f b x) :
    f x + b * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith

private theorem hasDerivAt_quadratic (b x : ℝ) :
    HasDerivAt (fun y : ℝ => b * y ^ 2) (2 * b * x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul b using 1
  simp [id]; ring

private theorem convex_sub_quadratic {D : Set ℝ} (hD : Convex ℝ D)
    {f f' f'' : ℝ → ℝ} {b : ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hdd : ∀ x ∈ D, HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ D, 2 * b ≤ f'' x) :
    ConvexOn ℝ D (fun x => f x - b * x ^ 2) := by
  have ha (x : ℝ) (hx : x ∈ D) :=
    (hd x hx).sub (hasDerivAt_quadratic b x)
  have hc (x : ℝ) (hx : x ∈ D) :=
    (hdd x hx).sub ((hasDerivAt_id x).const_mul (2 * b))
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => f' x - 2 * b * x)
    (f'' := fun x => f'' x - 2 * b) hD
  · exact fun x hx => (ha x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (ha x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    simpa only [id, mul_one] using (hc x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => sub_nonneg.mpr (hb x (interior_subset hx))

private theorem deriv_mono_sub {D : Set ℝ} (hD : Convex ℝ D) {f' f'' : ℝ → ℝ} {b : ℝ}
    (hdd : ∀ x ∈ D, HasDerivAt f' (f'' x) x) (hb : ∀ x ∈ D, b ≤ f'' x) :
    MonotoneOn (fun x => f' x - b * x) D := by
  have hd (x : ℝ) (hx : x ∈ D) : HasDerivAt (fun y => f' y - b * y) (f'' x - b) x := by
    simpa only [id, mul_one] using (hdd x hx).sub ((hasDerivAt_id x).const_mul b)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => f'' x - b) hD
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (hb x (interior_subset hx)))

private theorem curvature_inner {f f' f'' : ℝ → ℝ} {ε x : ℝ}
    (hx : x ∈ Icc (-4/1000 : ℝ) (4/1000))
    (h₁ : ∀ y ∈ Icc (-4/1000 : ℝ) (4/1000), HasDerivAt f (f' y) y)
    (h₂ : ∀ y ∈ Icc (-4/1000 : ℝ) (4/1000), HasDerivAt f' (f'' y) y)
    (hc : ∀ y ∈ Icc (-4/1000 : ℝ) (4/1000), 50 ≤ f'' y)
    (hs : |f' 0| ≤ 2 * ε) :
    f 0 - ε ^ 2 / 25 ≤ f x := by
  have hz : (0 : ℝ) ∈ Icc (-4/1000 : ℝ) (4/1000) := by norm_num
  have hconv := convex_sub_quadratic (convex_Icc _ _) (b := 25) h₁ h₂
    (fun y hy => by norm_num; exact hc y hy)
  have ht := tangent_lower hconv hz hx ((h₁ 0 hz).sub (hasDerivAt_quadratic 25 0))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at ht
  linarith [triangleCurvature_envelope (x := x) hs]

/-- The two curvature checks and the center-slope check imply the global
quadratic lower envelope in the large interval. -/
theorem triangle_curvature_global {f f' f'' : ℝ → ℝ} {ε x : ℝ}
    (hx : x ∈ Icc (-12/1000 : ℝ) (6/1000))
    (h₁ : ∀ y ∈ Icc (-12/1000 : ℝ) (6/1000), HasDerivAt f (f' y) y)
    (h₂ : ∀ y ∈ Icc (-12/1000 : ℝ) (6/1000), HasDerivAt f' (f'' y) y)
    (hbig : ∀ y ∈ Icc (-12/1000 : ℝ) (6/1000), 18 ≤ f'' y)
    (hsmall : ∀ y ∈ Icc (-4/1000 : ℝ) (4/1000), 50 ≤ f'' y)
    (hs : |f' 0| ≤ 2 * ε) (hε : ε ≤ 35/1000) :
    f 0 - ε ^ 2 / 25 ≤ f x := by
  let D := Icc (-12/1000 : ℝ) (6/1000)
  let d := Icc (-4/1000 : ℝ) (4/1000)
  have hsub : d ⊆ D := Icc_subset_Icc (by norm_num) (by norm_num)
  have hg (y : ℝ) (hy : y ∈ d) : f 0 - ε ^ 2 / 25 ≤ f y :=
    curvature_inner hy (fun j hj => h₁ j (hsub hj)) (fun j hj => h₂ j (hsub hj)) hsmall hs
  have hcv : ConvexOn ℝ D f := by
    simpa using convex_sub_quadratic (convex_Icc _ _) (b := 0) h₁ h₂
      (fun y hy => by linarith [hbig y hy])
  have hm := deriv_mono_sub (convex_Icc _ _) (b := 18) h₂ hbig
  have hz : (0 : ℝ) ∈ D := by norm_num [D]
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  by_cases hxd : x ∈ d
  · exact hg x hxd
  · have houtside : x < -4/1000 ∨ 4/1000 < x := by
      by_cases hl : x < -4/1000
      · exact Or.inl hl
      · apply Or.inr
        by_contra! hr
        exact hxd ⟨le_of_not_gt hl, hr⟩
    rcases houtside with h | h
    · have hmem : (-4 / 1000 : ℝ) ∈ d := by norm_num [d]
      have hmono := hm (hsub hmem) hz (by norm_num : (-4/1000 : ℝ) ≤ 0)
      have hdneg : f' (-4 / 1000) ≤ 0 := by linarith
      have htan := tangent_lower hcv (hsub hmem) hx (h₁ _ (hsub hmem))
      have hp := mul_nonneg_of_nonpos_of_nonpos hdneg
        (sub_nonpos.mpr h.le)
      exact (hg _ hmem).trans (by linarith)
    · have hmem : (4 / 1000 : ℝ) ∈ d := by norm_num [d]
      have hmono := hm hz (hsub hmem) (by norm_num : (0 : ℝ) ≤ 4/1000)
      have hdpos : 0 ≤ f' (4 / 1000) := by linarith
      have htan := tangent_lower hcv (hsub hmem) hx (h₁ _ (hsub hmem))
      have hp := mul_nonneg hdpos (sub_nonneg.mpr h.le)
      exact (hg _ hmem).trans (by linarith)

end Tridisk
