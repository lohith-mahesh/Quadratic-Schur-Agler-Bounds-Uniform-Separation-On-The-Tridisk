import Tridisk.MixedDegree.PinnedSliceRadial

/-! Degree-six rational certification of a radial shift cap. The radius
where the global gain bound suffices may be separated from the region
where the squared three-node interpolation bound is needed. -/

namespace Tridisk.MixedDegree

/-- Denominator-cleared target for the positive square root in the
three-node interpolation bound. -/
noncomputable def pinnedSliceRadialCapL (a g β h x : ℝ) : ℝ :=
  (x^2+g+β*(1-x^2))*(1+h*x)+2*h*a*x*(1-x^2)

/-- A degree-six polynomial in the radius (x), with rational
coefficients when the four shape parameters are rational. -/
noncomputable def pinnedSliceRadialCapPolynomial (a g β h x : ℝ) : ℝ :=
  pinnedSliceRadialCapL a g β h x ^ 2 - x^2*(1+h*x)^2*(1+h^2/(1-h^2)*(1-x^2))

/-- Any nonnegative squared cap gives a bound on the reversed gain at
that radius. The square was taken only after both sides were nonnegative. -/
theorem pinnedSliceRadialGain_le_of_squared_cap (a₀ a g β h x : ℝ) (b d : ℂ)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hh : 0 ≤ h) (hh' : h < 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hP : 0 ≤ pinnedSliceRadialCapPolynomial a₀ g β h x) :
    pinnedSliceRadialGain a b d x ≤ g+β*(1-x^2) := by
  by_cases h1 : x = 1
  · subst x
    have hup := htor 1 (by simp)
    unfold pinnedSliceRadialGain
    norm_num at hup ⊢
    linarith only [hup,hg]
  have hx1 : x < 1 := lt_of_le_of_ne hx' h1
  have ht : 0 ≤ 1-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by positivity)]
  by_cases hzero : h = 0
  · rw [hzero] at hP
    have hr := (pinnedSliceRadialGain_le a x b d (ha₀.trans ha) hx hx' htor).trans
      (mul_le_of_le_one_right (mul_nonneg hx (sub_nonneg.mpr hx'))
        (norm_linearCoefficient_le_one_of_torus (a : ℂ) b d htor))
    have hn : 0 ≤ x^2+g+β*(1-x^2) := by positivity
    have hxcap : x ≤ x^2+g+β*(1-x^2) := by
      apply (sq_le_sq₀ hx hn).1
      simpa [pinnedSliceRadialCapPolynomial,pinnedSliceRadialCapL,sub_nonneg] using hP
    linarith only [hr,hxcap]
  have hh0 : 0 < h := lt_of_le_of_ne hh (Ne.symm hzero)
  let v := h^2/(1-h^2)
  have hv₀ : 0 ≤ 1-h^2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hh'.le) (show 0 ≤ 1+h by positivity)
    nlinarith only [hmul]
  have hv : 0 ≤ v := div_nonneg (sq_nonneg _) hv₀
  have hden : 0 < 1+h*x := by positivity
  have hK : 0 ≤ Real.sqrt (1+v*(1-x^2)) := Real.sqrt_nonneg _
  let K := Real.sqrt (1+v*(1-x^2))
  have hKs : K^2 = 1+v*(1-x^2) := Real.sq_sqrt (by positivity)
  have hLs : 0 ≤ pinnedSliceRadialCapL a₀ g β h x := by
    unfold pinnedSliceRadialCapL
    positivity
  have hKcap : x*(1+h*x)*K ≤ pinnedSliceRadialCapL a₀ g β h x := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ x*(1+h*x)*K) hLs).1
    rw [mul_pow,mul_pow,hKs]
    change 0 ≤ pinnedSliceRadialCapL a₀ g β h x ^ 2-x^2*(1+h*x)^2*(1+v*(1-x^2)) at hP
    linarith only [hP]
  have hCap : x*K ≤ x^2+g+β*(1-x^2)+2*h*a₀*x*(1-x^2)/(1+h*x) := by
    have hK' : x*K ≤ pinnedSliceRadialCapL a₀ g β h x/(1+h*x) := (le_div_iff₀ hden).2
      (by convert hKcap using 1 <;> ring)
    convert hK' using 1
    unfold pinnedSliceRadialCapL
    field_simp [hden.ne']
    <;> ring
  have hKdiff : K-1 = v*(1-x^2)/(1+K) := by
    apply (eq_div_iff (by positivity : 1+K ≠ 0)).2
    nlinarith only [hKs]
  have hI := pinnedSliceRadialGain_le_interpolation a x h b d
    (ha₀.trans ha) hx hx1 hh0 hh' htor
  change pinnedSliceRadialGain a b d x ≤
    x*(1-x)*(1-2*h*a*(1+x)/(1+h*x)+(1+x)*v/(1+K)) at hI
  have hFactor : x*(1-x)*(1-2*h*a*(1+x)/(1+h*x)+(1+x)*v/(1+K)) =
      x*K-x^2-2*h*a*x*(1-x^2)/(1+h*x) := by
    rw [show x*(1-x)*(1-2*h*a*(1+x)/(1+h*x)+(1+x)*v/(1+K)) =
      x-x^2-2*h*a*x*(1-x^2)/(1+h*x)+x*(v*(1-x^2)/(1+K)) by ring,
      ← hKdiff]
    ring
  rw [hFactor] at hI
  have hmono :
      2*h*a₀*x*(1-x^2)/(1+h*x) ≤ 2*h*a*x*(1-x^2)/(1+h*x) := by
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity)) hx) ht
  linarith only [hCap,hI,hmono]


/-- For low radii the global gain bound may be stronger; only the other
radii need a polynomial witness. The witness may vary from piece to piece. -/
theorem pinnedSliceRadialGain_le_of_cut_and_squared_cap
    (a₀ a g β c m : ℝ) (b d : ℂ)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hc : 0 ≤ c) (hcap : m ≤ g+β*(1-c^2))
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pinnedSliceRadialGain a b d x ≤ m)
    (hP : ∀ x : ℝ, c < x → x ≤ 1 →
      ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ 0 ≤ pinnedSliceRadialCapPolynomial a₀ g β h x) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pinnedSliceRadialGain a b d x ≤ g+β*(1-x^2) := by
  intro x hx hx'
  by_cases hxc : x ≤ c
  · have hsq := (sq_le_sq₀ hx hc).2 hxc
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hβ
    exact (hm x hx hx').trans (hcap.trans (add_le_add_left hh g))
  · obtain ⟨h,hh,hh',hP⟩ := hP x (lt_of_not_ge hxc) hx'
    exact pinnedSliceRadialGain_le_of_squared_cap a₀ a g β h x b d ha₀ ha hg hβ hh hh'
      hx hx' htor hP

end Tridisk.MixedDegree
