import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The distinguished-side torus path from the triangle reduction in Section 3.
The moving pair is parameterized by the length of its positive real resultant. -/

namespace Tridisk

open ComplexConjugate Set

private noncomputable def triangleRadius (a b c s : ℝ) : ℝ :=
  b + c - (b + c - a) * min (s ^ 2) 1

private noncomputable def triangleReal (a b c s : ℝ) : ℝ :=
  let r := triangleRadius a b c s
  (r ^ 2 + b ^ 2 - c ^ 2) / (2 * r)

private noncomputable def triangleImag (a b c s : ℝ) : ℝ :=
  let r := triangleRadius a b c s
  s * Real.sqrt ((b + c - a) * (b + c + r) * (r ^ 2 - (b - c) ^ 2)) / (2 * r)

/-- The first moving side; the distinguished summand is the fixed point \(-a\). -/
noncomputable def triangleFirst (a b c s : ℝ) : ℂ :=
  ⟨triangleReal a b c s, triangleImag a b c s⟩

/-- The second moving side; the moving pair has nonnegative real resultant. -/
noncomputable def triangleSecond (a b c s : ℝ) : ℂ :=
  (triangleRadius a b c s : ℂ) - triangleFirst a b c s

private theorem triangleRadius_bounds {a b c : ℝ} (h : a ≤ b + c) (s : ℝ) :
    a ≤ triangleRadius a b c s ∧ triangleRadius a b c s ≤ b + c := by
  have hD : 0 ≤ b + c - a := sub_nonneg.mpr h
  have h0 : 0 ≤ min (s ^ 2) 1 := le_min (sq_nonneg s) (by norm_num)
  have h1 : min (s ^ 2) 1 ≤ 1 := min_le_right _ _
  unfold triangleRadius
  constructor <;> nlinarith [mul_nonneg hD h0, mul_nonneg hD (sub_nonneg.mpr h1)]

private theorem continuous_triangleRadius (a b c : ℝ) :
    Continuous (triangleRadius a b c) := by
  unfold triangleRadius
  fun_prop

theorem continuous_triangleFirst {a b c : ℝ} (ha : 0 < a) (h : a ≤ b + c) :
    Continuous (triangleFirst a b c) := by
  have hr := continuous_triangleRadius a b c
  have hn (s : ℝ) : (2 * triangleRadius a b c s : ℝ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ne_of_gt (lt_of_lt_of_le ha (triangleRadius_bounds h s).1))
  have hx : Continuous (triangleReal a b c) := by
    unfold triangleReal
    dsimp only
    exact (show Continuous (fun s : ℝ => triangleRadius a b c s ^ 2 + b ^ 2 - c ^ 2) by
      fun_prop).div (by fun_prop) hn
  have hy : Continuous (triangleImag a b c) := by
    unfold triangleImag
    dsimp only
    exact (show Continuous (fun s : ℝ => s * Real.sqrt
      ((b + c - a) * (b + c + triangleRadius a b c s) *
      (triangleRadius a b c s ^ 2 - (b - c) ^ 2))) by fun_prop).div (by fun_prop) hn
  have he : triangleFirst a b c = fun s =>
      (triangleReal a b c s : ℂ) + (triangleImag a b c s : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [triangleFirst, Complex.mul_re, Complex.mul_im]
  rw [he]
  exact (Complex.continuous_ofReal.comp hx).add ((Complex.continuous_ofReal.comp hy).mul
    continuous_const)

theorem continuous_triangleSecond {a b c : ℝ} (ha : 0 < a) (h : a ≤ b + c) :
    Continuous (triangleSecond a b c) := by
  unfold triangleSecond
  exact (Complex.continuous_ofReal.comp (continuous_triangleRadius a b c)).sub
    (continuous_triangleFirst ha h)

private theorem triangleFirst_coordinates_sq {a b c s : ℝ} (ha : 0 < a)
    (hh : a ≤ b + c) (hbc : b - c ≤ a) (hcb : c - b ≤ a) (hs : s ∈ Icc (-1 : ℝ) 1) :
    triangleReal a b c s ^ 2 + triangleImag a b c s ^ 2 = b ^ 2 := by
  let r := triangleRadius a b c s
  obtain ⟨hra, hrmax⟩ := triangleRadius_bounds hh s
  change a ≤ r at hra
  change r ≤ b + c at hrmax
  have hr : 0 < r := lt_of_lt_of_le ha hra
  have hd : 0 ≤ b + c - a := sub_nonneg.mpr hh
  have hp : 0 ≤ b + c + r := by linarith
  have hdiff : 0 ≤ r ^ 2 - (b - c) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r - (b - c) by linarith)
      (show 0 ≤ r + (b - c) by linarith)]
  have hsq : s ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1+s := by linarith [hs.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) h0]
  have hid : b + c - r = (b + c - a) * s ^ 2 := by
    dsimp [r, triangleRadius]
    rw [min_eq_left hsq]
    ring
  have hnum : (r ^ 2 + b ^ 2 - c ^ 2) ^ 2 +
      s ^ 2 * ((b + c - a) * (b + c + r) * (r ^ 2 - (b - c) ^ 2)) =
      (2 * r) ^ 2 * b ^ 2 := by
    calc
      _ = (r ^ 2 + b ^ 2 - c ^ 2) ^ 2 +
          ((b + c - a) * s ^ 2) * (b + c + r) * (r ^ 2 - (b - c) ^ 2) := by ring
      _ = _ := by rw [← hid]; ring
  change ((r ^ 2 + b ^ 2 - c ^ 2) / (2 * r)) ^ 2 +
    (s * Real.sqrt ((b + c - a) * (b + c + r) * (r ^ 2 - (b - c) ^ 2)) / (2 * r)) ^ 2 = b ^ 2
  simp only [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hd hp) hdiff)]
  rw [← add_div, hnum, mul_pow (2 : ℝ) r]
  field_simp [ne_of_gt hr]

/-- The moving sides keep their prescribed lengths on the entire path. -/
theorem triangle_path_norms {a b c s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : a ≤ b+c) (hbc : b-c ≤ a) (hcb : c-b ≤ a) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖triangleFirst a b c s‖ = b ∧ ‖triangleSecond a b c s‖ = c := by
  have h1 := triangleFirst_coordinates_sq ha hh hbc hcb hs
  let r := triangleRadius a b c s
  let x := triangleReal a b c s
  let y := triangleImag a b c s
  have hr : 0 < r := lt_of_lt_of_le ha (triangleRadius_bounds hh s).1
  have hx : 2*r*x = r^2+b^2-c^2 := by
    change 2*r*((r^2+b^2-c^2)/(2*r)) = _
    field_simp [ne_of_gt hr]
  change x^2+y^2=b^2 at h1
  constructor
  · rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (x*x+y*y) = b
    rw [show x*x+y*y = b^2 by nlinarith]
    exact Real.sqrt_sq hb
  · rw [Complex.norm_def, Complex.normSq_apply]
    simp only [triangleSecond, triangleFirst, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_sub]
    change Real.sqrt ((r-x)*(r-x)+(-y)*(-y)) = c
    rw [show (r-x)*(r-x)+(-y)*(-y) = c^2 by nlinarith]
    exact Real.sqrt_sq hc

/-- The resultant of all three sides is bounded by the manuscript's \(S_0-2a\). -/
theorem triangle_path_residual {a b c : ℝ} (h : a ≤ b + c) (s : ℝ) :
    ‖-(a : ℂ) + triangleFirst a b c s + triangleSecond a b c s‖ ≤ b+c-a := by
  have he : -(a : ℂ) + triangleFirst a b c s + triangleSecond a b c s =
      ((triangleRadius a b c s - a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    unfold triangleSecond
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (triangleRadius_bounds h s).1)]
  linarith [(triangleRadius_bounds h s).2]


private theorem triangleRadius_one (a b c : ℝ) : triangleRadius a b c 1 = a := by
  unfold triangleRadius
  norm_num

private theorem triangleRadius_neg (a b c s : ℝ) :
    triangleRadius a b c (-s) = triangleRadius a b c s := by
  simp only [triangleRadius, neg_sq]

theorem triangleFirst_neg (a b c s : ℝ) :
    triangleFirst a b c (-s) = conj (triangleFirst a b c s) := by
  apply Complex.ext
  · simp only [triangleFirst, Complex.conj_re]
    unfold triangleReal
    rw [triangleRadius_neg]
  · simp only [triangleFirst, Complex.conj_im]
    unfold triangleImag
    rw [triangleRadius_neg]
    dsimp only
    simp only [neg_mul, neg_div]

theorem triangleSecond_neg (a b c s : ℝ) :
    triangleSecond a b c (-s) = conj (triangleSecond a b c s) := by
  unfold triangleSecond
  rw [triangleRadius_neg, triangleFirst_neg, map_sub, Complex.conj_ofReal]

/-- The moving pair closes the triangle at both endpoints. -/
theorem triangle_path_sum_endpoints (a b c : ℝ) :
    triangleFirst a b c (-1) + triangleSecond a b c (-1) = (a : ℂ) ∧
    triangleFirst a b c 1 + triangleSecond a b c 1 = (a : ℂ) := by
  unfold triangleSecond
  simp only [triangleRadius_neg, triangleRadius_one]
  constructor <;> ring

private theorem complex_norm_coordinates (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Any fixed closure of the moving pair is one of the two canonical endpoints. -/
theorem triangle_closure_endpoints {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : a ≤ b+c) (hbc : b-c ≤ a) (hcb : c-b ≤ a) {u v : ℂ}
    (hu : ‖u‖ = b) (hv : ‖v‖ = c) (hs : u+v=(a : ℂ)) :
    ((u,v) = (triangleFirst a b c (-1),triangleSecond a b c (-1))) ∨
    ((u,v) = (triangleFirst a b c 1,triangleSecond a b c 1)) := by
  have hu2 : u.re^2+u.im^2=b^2 := by rw [← complex_norm_coordinates, hu]
  have hv2 : (a-u.re)^2+(-u.im)^2=c^2 := by
    have h1 := congrArg Complex.re hs
    have h2 := congrArg Complex.im hs
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    rw [show a-u.re=v.re by linarith, show -u.im=v.im by linarith,
      ← complex_norm_coordinates, hv]
  have hRe : u.re = (a^2+b^2-c^2)/(2*a) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero (ne_of_gt ha))).2
    nlinarith
  have hRe1 : (triangleFirst a b c 1).re = u.re := by
    simp only [triangleFirst, triangleReal, triangleRadius_one, hRe]
  have hU := (triangle_path_norms ha hb hc hh hbc hcb (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)).1
  have him2 : u.im^2 = (triangleFirst a b c 1).im^2 := by
    have hs := complex_norm_coordinates (triangleFirst a b c 1)
    rw [hU, hRe1] at hs
    linarith
  have hfactor : (u.im - (triangleFirst a b c 1).im) *
      (u.im + (triangleFirst a b c 1).im) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with h | h
  · right
    have he : u = triangleFirst a b c 1 := by
      apply Complex.ext hRe1.symm
      linarith
    have he' : v = triangleSecond a b c 1 := by
      have hh' := (triangle_path_sum_endpoints a b c).2
      rw [← he] at hh'
      exact add_left_cancel (hs.trans hh'.symm)
    rw [he, he']
  · left
    have he : u = triangleFirst a b c (-1) := by
      rw [triangleFirst_neg]
      apply Complex.ext
      · simpa only [Complex.conj_re] using hRe1.symm
      · simp only [Complex.conj_im]
        linarith
    have he' : v = triangleSecond a b c (-1) := by
      have hh' := (triangle_path_sum_endpoints a b c).1
      rw [← he] at hh'
      exact add_left_cancel (hs.trans hh'.symm)
    rw [he, he']


private theorem triangle_inequalities_of_closure {a b c : ℝ} {u v : ℂ}
    (ha : 0 ≤ a) (hu : ‖u‖ = b) (hv : ‖v‖ = c) (h : u+v=(a : ℂ)) :
    a ≤ b+c ∧ b-c ≤ a ∧ c-b ≤ a := by
  have h1 := norm_add_le u v
  have ha' : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [h, ha', hu, hv] at h1
  have h2 := norm_sub_le (a : ℂ) v
  have h3 := norm_sub_le (a : ℂ) u
  rw [← h, add_sub_cancel_right, hu, h, ha', hv] at h2
  rw [← h, add_sub_cancel_left, hv, h, ha', hu] at h3
  exact ⟨h1, by linarith, by linarith⟩

/-- Any continuous sign-changing test on the two closures has a zero on the path. -/
theorem exists_triangle_path_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (F : ℂ × ℂ → ℝ) (hF : Continuous F) {u v u' v' : ℂ}
    (hu : ‖u‖ = b) (hv : ‖v‖ = c) (hu' : ‖u'‖ = b) (hv' : ‖v'‖ = c)
    (h : u+v=(a : ℂ)) (h' : u'+v'=(a : ℂ))
    (hm : F (u,v) ≤ 0) (hp : 0 ≤ F (u',v')) :
    ∃ s ∈ Icc (-1 : ℝ) 1, F (triangleFirst a b c s, triangleSecond a b c s) = 0 ∧
      ‖triangleFirst a b c s‖ = b ∧ ‖triangleSecond a b c s‖ = c ∧
      ‖-(a : ℂ) + triangleFirst a b c s + triangleSecond a b c s‖ ≤ b+c-a := by
  obtain ⟨hh,hbc,hcb⟩ := triangle_inequalities_of_closure ha.le hu hv h
  let g (s : ℝ) := F (triangleFirst a b c s, triangleSecond a b c s)
  have hg : Continuous g :=
    hF.comp ((continuous_triangleFirst ha hh).prodMk (continuous_triangleSecond ha hh))
  have hx : ∃ s ∈ Icc (-1 : ℝ) 1, g s = 0 := by
    rcases triangle_closure_endpoints ha hb hc hh hbc hcb hu hv h with h₀ | h₀
    · rw [h₀] at hm
      change g (-1) ≤ 0 at hm
      rcases triangle_closure_endpoints ha hb hc hh hbc hcb hu' hv' h' with h₁ | h₁
      · rw [h₁] at hp
        exact ⟨-1, by norm_num, le_antisymm hm hp⟩
      · rw [h₁] at hp
        exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hg.continuousOn ⟨hm,hp⟩
    · rw [h₀] at hm
      change g 1 ≤ 0 at hm
      rcases triangle_closure_endpoints ha hb hc hh hbc hcb hu' hv' h' with h₁ | h₁
      · rw [h₁] at hp
        exact intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hg.continuousOn ⟨hm,hp⟩
      · rw [h₁] at hp
        exact ⟨1, by norm_num, le_antisymm hm hp⟩
  obtain ⟨s,hs,hg0⟩ := hx
  obtain ⟨hs₁,hs₂⟩ := triangle_path_norms ha hb hc hh hbc hcb hs
  exact ⟨s,hs,hg0,hs₁,hs₂,triangle_path_residual hh s⟩


/-- Lift the moving sides back to a torus triple by fixed nonzero coefficients.
The test is required to be invariant under common unit rotations. -/
theorem exists_weighted_triangle_zero (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (F : ℂ × ℂ × ℂ → ℝ) (hF : Continuous F)
    (hrot : ∀ (v x y z : ℂ), ‖v‖ = 1 → F (v*x,v*y,v*z) = F (x,y,z))
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℂ}
    (hx₁ : ‖x₁‖=1) (hy₁ : ‖y₁‖=1) (hz₁ : ‖z₁‖=1)
    (hx₂ : ‖x₂‖=1) (hy₂ : ‖y₂‖=1) (hz₂ : ‖z₂‖=1)
    (h₁ : A*x₁+B*y₁+C*z₁=0) (h₂ : A*x₂+B*y₂+C*z₂=0)
    (hm : F (x₁,y₁,z₁) ≤ 0) (hp : 0 ≤ F (x₂,y₂,z₂)) :
    ∃ x y z : ℂ, ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧ F (x,y,z)=0 ∧
      ∃ h : ℝ, 0 ≤ h ∧ h ≤ ‖B‖+‖C‖-‖A‖ ∧
        A*x = -(↑‖A‖ : ℂ) ∧ A*x+B*y+C*z=(h : ℂ) := by
  let a := ‖A‖
  let b := ‖B‖
  let c := ‖C‖
  have ha : 0 < a := norm_pos_iff.mpr hA
  have hb : 0 < b := norm_pos_iff.mpr hB
  have hc : 0 < c := norm_pos_iff.mpr hC
  let x₀ : ℂ := -(a : ℂ)/A
  have hAx : A*x₀ = -(a : ℂ) := by dsimp [x₀]; field_simp [hA] <;> ring
  have hx₀ : ‖x₀‖ = 1 := by
    unfold x₀
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le]
    change a/a=1
    exact div_self (ne_of_gt ha)
  let f (uv : ℂ × ℂ) := F (x₀,uv.1/B,uv.2/C)
  have hf : Continuous f := by
    exact hF.comp (continuous_const.prodMk
      ((continuous_fst.div_const B).prodMk (continuous_snd.div_const C)))
  have rotateClosure (x y z : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
      (h : A*x+B*y+C*z=0) :
      ∃ u v : ℂ, ‖u‖=b ∧ ‖v‖=c ∧ u+v=(a : ℂ) ∧ f (u,v)=F (x,y,z) := by
    have hxn : x ≠ 0 := by intro h; simp [h] at hx
    let d := x₀/x
    have hd : ‖d‖=1 := by simp [d, norm_div, hx₀, hx]
    have hdx : d*x=x₀ := by dsimp [d]; exact div_mul_cancel₀ _ hxn
    let u := B*(d*y)
    let v := C*(d*z)
    have hfu : u/B=d*y := by dsimp [u]; field_simp [hB] <;> ring
    have hfv : v/C=d*z := by dsimp [v]; field_simp [hC] <;> ring
    refine ⟨u,v,?_,?_,?_,?_⟩
    · simp [u, norm_mul, hd, hy, b]
    · simp [v, norm_mul, hd, hz, c]
    · calc
        u+v = d*(A*x+B*y+C*z)-A*x₀ := by
          rw [← hdx]; dsimp [u,v]; ring
        _ = (a : ℂ) := by rw [h,hAx]; ring
    · dsimp [f]
      rw [hfu,hfv,← hdx,hrot _ _ _ _ hd]
  obtain ⟨u,v,hu,hv,hs,hf1⟩ := rotateClosure x₁ y₁ z₁ hx₁ hy₁ hz₁ h₁
  obtain ⟨u',v',hu',hv',hs',hf2⟩ := rotateClosure x₂ y₂ z₂ hx₂ hy₂ hz₂ h₂
  have hm' : f (u,v) ≤ 0 := by rwa [hf1]
  have hp' : 0 ≤ f (u',v') := by rwa [hf2]
  obtain ⟨s,_,hf0,hsu,hsv,hres⟩ := exists_triangle_path_zero ha hb.le hc.le
    f hf hu hv hu' hv' hs hs' hm' hp'
  refine ⟨x₀,triangleFirst a b c s/B,triangleSecond a b c s/C,hx₀,?_,?_,hf0,?_⟩
  · rw [norm_div, hsu]
    exact div_self (ne_of_gt hb)
  · rw [norm_div, hsv]
    exact div_self (ne_of_gt hc)
  · have hbu : B*(triangleFirst a b c s/B) = triangleFirst a b c s := by
      rw [mul_comm, div_mul_cancel₀ _ hB]
    have hcv : C*(triangleSecond a b c s/C) = triangleSecond a b c s := by
      rw [mul_comm, div_mul_cancel₀ _ hC]
    obtain ⟨hh,_,_⟩ := triangle_inequalities_of_closure ha.le hu hv hs
    let h := triangleRadius a b c s-a
    have hpos : 0 ≤ h := sub_nonneg.mpr (triangleRadius_bounds hh s).1
    have hbound : h ≤ b+c-a := by
      dsimp [h]
      linarith [(triangleRadius_bounds hh s).2]
    refine ⟨h,hpos,hbound,hAx,?_⟩
    rw [hAx,hbu,hcv]
    dsimp [h]
    rw [Complex.ofReal_sub]
    unfold triangleSecond
    ring

end Tridisk
