import Tridisk.Foundations.Constants
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Algebraic phase maximization for the full permutation-symmetric slice
estimate. The phase argument works directly in Cartesian coordinates. -/

namespace Tridisk

/-- Worst-phase lower bound for the quadratic-plus-linear projection,
written on the unit quadrant without trigonometric parametrization. -/
theorem symmetricConstant_quadrant_projection
    (a b x y u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x^2+y^2=b^2) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
      a*(1-2*u^2)+b*u ≤ a*(1-2*v^2)+x*Real.sqrt (1-v^2)+y*v := by
  have hyb : y ≤ b := (sq_le_sq₀ hy hb).1 (by nlinarith only [hxy,sq_nonneg x])
  by_cases hb0 : b = 0
  · refine ⟨u,hu,hu',?_⟩
    have h : 0 ≤ x*Real.sqrt (1-u^2)+y*u := by positivity
    rw [hb0,zero_mul,add_zero]; linarith only [h]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases h : y ≤ b*u
  · let v := y/b
    have hv : 0 ≤ v := div_nonneg hy hb
    have hvu : v ≤ u := (div_le_iff₀ hbpos).2 (by linarith only [h])
    have hv' : v ≤ 1 := hvu.trans hu'
    have hc : 0 ≤ 1-v^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 1+v by positivity)]
    have hs : Real.sqrt (1-v^2) = x/b := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hx hb)).1
      rw [Real.sq_sqrt hc]
      dsimp [v]
      field_simp [hb0]
      nlinarith only [hxy]
    have hl : x*Real.sqrt (1-v^2)+y*v=b := by
      rw [hs]
      dsimp [v]
      field_simp [hb0]
      nlinarith only [hxy]
    have hvs : v^2 ≤ u^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u+v by positivity)]
    refine ⟨v,hv,hv',?_⟩
    rw [show a*(1-2*v^2)+x*Real.sqrt (1-v^2)+y*v =
      a*(1-2*v^2)+(x*Real.sqrt (1-v^2)+y*v) by ring, hl]
    nlinarith only [mul_le_mul_of_nonneg_left hvs ha,mul_le_of_le_one_right hb hu']
  · have hz : 0 ≤ 1-u^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+u by positivity)]
    have h0 : 0 ≤ b+y-2*b*u^2 := by
      have h1 : u^2 ≤ u := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu')]
      nlinarith only [le_of_not_ge h,mul_le_mul_of_nonneg_left h1 hb,
        mul_le_of_le_one_right hb hu']
    have hlin : (b-y)*u ≤ x*Real.sqrt (1-u^2) := by
      apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hyb) hu) (by positivity)).1
      rw [mul_pow,mul_pow,Real.sq_sqrt hz]
      have he : x^2*(1-u^2)-(b-y)^2*u^2 = (b-y)*(b+y-2*b*u^2) := by
        linear_combination (1-u^2)*hxy
      linarith only [he,mul_nonneg (sub_nonneg.mpr hyb) h0]
    refine ⟨u,hu,hu',?_⟩
    linarith only [hlin]

/-- Maximal value of the minimizing real phase, with a division-free zero
case and the two branches of the exact quadratic optimization. -/
noncomputable def symmetricConstant_increment (a b : ℝ) : ℝ :=
  if 0 < a ∧ b ≤ 4*a then a+b^2/(8*a) else b-a

theorem symmetricConstant_increment_attained (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      symmetricConstant_increment a b = a*(1-2*u^2)+b*u := by
  by_cases h : 0 < a ∧ b ≤ 4*a
  · have ha' := h.1
    refine ⟨b/(4*a),by positivity,(div_le_one (by positivity)).2 h.2,?_⟩
    rw [symmetricConstant_increment,if_pos h]
    field_simp [h.1.ne']
    <;> ring
  · refine ⟨1,zero_le_one,le_rfl,?_⟩
    rw [symmetricConstant_increment,if_neg h]
    ring

/-- Quantitative arithmetic part of (4.9), with rational constants. -/
theorem symmetricConstant_increment_gamma (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a/50+(9/25)*b ≤ gamma*symmetricConstant_increment a b-a := by
  have hg : (12313:ℝ)/10000 ≤ gamma := gamma_bounds.1.le
  by_cases h : 0 < a ∧ b ≤ 4*a
  · rw [symmetricConstant_increment,if_pos h]
    apply le_of_mul_le_mul_right _ h.1
    have he : (gamma*(a+b^2/(8*a))-a)*a = (gamma-1)*a^2+gamma*b^2/8 := by
      field_simp [h.1.ne']
      <;> ring
    rw [he]
    have h0 : (2106/10000:ℝ) ≤ gamma-51/50 := by linarith only [hg]
    have h1 : (2/13:ℝ) ≤ gamma/8 := by linarith only [hg]
    nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg a),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg b),
      mul_nonneg (by norm_num : (0:ℝ) ≤ 2/13) (sq_nonneg (b-(117/100)*a))]
  · rw [symmetricConstant_increment,if_neg h]
    have hba : 4*a ≤ b := by
      by_cases hp : 0 < a
      · exact (lt_of_not_ge (fun h' => h ⟨hp,h'⟩)).le
      · linarith only [hp,ha,hb]
    have hgap : (9/25:ℝ) ≤ (3*gamma/4-51/200) := by linarith only [hg]
    have hf : 0 ≤ gamma+51/50 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hba hf,
      mul_le_mul_of_nonneg_right hgap hb]

/-- Small mean branch: any pair of shape probes furnishing (4.9) yields a
strict gap unless the constant and linear coefficients vanish. -/
theorem symmetricConstant_small_mean_gap (K H C L b S t : ℝ)
    (_hK : 0 ≤ K) (hHK : H ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : (5/12)*L ≤ b) (_ht0 : 0 ≤ t) (ht : t ≤ 1/7)
    (hprobe : K/gamma+symmetricConstant_increment C b ≤ S) :
    K+C+t*L+(H-K)*t^2 + C/50+L/140 ≤ gamma*S := by
  have hb0 : 0 ≤ b := by linarith only [hb,hL]
  have hinc := symmetricConstant_increment_gamma C b hC hb0
  have hprobe' := mul_le_mul_of_nonneg_left hprobe gamma_pos.le
  have he : gamma*(K/gamma+symmetricConstant_increment C b) =
      K+gamma*symmetricConstant_increment C b := by
    field_simp [gamma_pos.ne'] <;> ring
  rw [he] at hprobe'
  have htK := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hHK) (sq_nonneg t)
  have htL := mul_le_mul_of_nonneg_right ht hL
  linarith only [hinc,hprobe',htK,htL,hb]

open scoped ComplexConjugate

private theorem symmetricConstant_align (c : ℂ) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ η*c = (‖c‖ : ℂ) := by
  by_cases hc : c = 0
  · exact ⟨1,norm_one,by simp [hc]⟩
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let η := conj c / (‖c‖ : ℂ)
  refine ⟨η,?_,?_⟩
  · dsimp [η]
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc',
      div_self hc'.ne']
  · dsimp [η]
    rw [div_mul_eq_mul_div,mul_comm (conj c),Complex.mul_conj,← Complex.sq_norm,
      Complex.ofReal_pow,pow_two]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc'.ne')

/-- Projection bound for arbitrary complex phases in the constant and
linear terms of the rotation. -/
theorem symmetricConstant_complex_projection (C L : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ symmetricConstant_increment ‖C‖ ‖L‖ ≤ (C*z^2+L*z).re := by
  obtain ⟨η,hη,hC⟩ := symmetricConstant_align C
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq η (by decide : 0 < (2:ℕ))
  have hNr : ‖r‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,hr,hη,one_pow]
  let Z := L*r
  have hZ : ‖Z‖ = ‖L‖ := by dsimp [Z]; rw [norm_mul,hNr,mul_one]
  have habs : |Z.re|^2+|Z.im|^2=‖L‖^2 := by
    rw [← hZ,Complex.sq_norm,Complex.normSq_apply,sq_abs,sq_abs]
    ring
  obtain ⟨u,hu,hu',hm⟩ := symmetricConstant_increment_attained ‖C‖ ‖L‖ (norm_nonneg _) (norm_nonneg _)
  obtain ⟨v,hv,hv',hp⟩ := symmetricConstant_quadrant_projection ‖C‖ ‖L‖ |Z.re| |Z.im| u
    (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (abs_nonneg _) habs hu hu'
  let t := Real.sqrt (1-v^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2=1-v^2 := Real.sq_sqrt (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 1+v by positivity)])
  let s : ℝ := if 0 ≤ Z.re then t else -t
  let u' : ℝ := if 0 ≤ Z.im then -v else v
  let w : ℂ := ⟨s,u'⟩
  have hs2 : s^2=t^2 := by dsimp [s]; split <;> ring
  have hu2 : u'^2=v^2 := by dsimp [u']; split <;> ring
  have hj₁ : Z.re*s=|Z.re| *t := by
    unfold s
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
      ring
  have hj₂ : (-Z.im)*u'=|Z.im| *v := by
    unfold u'
    split
    · rw [abs_of_nonneg (by assumption)]
      ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change s*s+u'*u'=1^2
    nlinarith only [hs2,hu2,ht2]
  refine ⟨r*w,by rw [norm_mul,hNr,hw,mul_one],?_⟩
  have he : C*(r*w)^2+L*(r*w) = (‖C‖ : ℂ)*w^2+Z*w := by
    rw [mul_pow,show C*(r^2*w^2)=(r^2*C)*w^2 by ring,hr,hC]
    dsimp [Z]
    ring
  rw [he,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  have hwr : (w^2).re=1-2*v^2 := by
    rw [pow_two,Complex.mul_re]
    change s*s-u'*u'=1-2*v^2
    nlinarith only [hs2,hu2,ht2]
  have hZr : (Z*w).re=|Z.re| *t+|Z.im| *v := by
    rw [Complex.mul_re]
    change Z.re*s-Z.im*u'=_
    linarith only [hj₁,hj₂]
  rw [hwr,hZr,hm]
  dsimp [t]
  linarith only [hp]

/-- Norm bound on all common rotations implies the sharp additive increment
over the quadratic part, as needed in (4.9). -/
theorem symmetricConstant_norm_rotation_increment (q l c : ℂ) (S : ℝ)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖q*z^2+l*z+c‖ ≤ S) :
    ‖q‖+symmetricConstant_increment ‖c‖ ‖l‖ ≤ S := by
  obtain ⟨η,hη,hq⟩ := symmetricConstant_align q
  obtain ⟨z,hz,hproj⟩ := symmetricConstant_complex_projection (η*c) (η*l)
  rw [norm_mul,norm_mul,hη,one_mul,one_mul] at hproj
  have hzn : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  have hi := h z⁻¹ (by rw [norm_inv,hz,inv_one])
  have hrot : η*z^2*(q*(z⁻¹)^2+l*z⁻¹+c) = η*q+((η*c)*z^2+(η*l)*z) := by
    field_simp [hzn]
    <;> ring
  have hN : ‖η*q+((η*c)*z^2+(η*l)*z)‖ ≤ S := by
    rw [← hrot,norm_mul,norm_mul,hη,norm_pow,hz,one_pow,one_mul,one_mul]
    exact hi
  have hre := (Complex.re_le_norm (η*q+((η*c)*z^2+(η*l)*z))).trans hN
  rw [Complex.add_re,hq,Complex.ofReal_re] at hre
  linarith only [hre,hproj]

end Tridisk
