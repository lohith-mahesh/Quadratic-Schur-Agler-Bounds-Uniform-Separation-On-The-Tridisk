import Tridisk.Homogeneous.EquilateralUpper
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exact scalar norm on the symmetric family near the equilateral
parameter, including its first variation. -/

namespace Tridisk

open Filter
open scoped ENNReal Topology

/-- Vertex of the discriminant upper parabola for the squared norm. -/
noncomputable def symmetricVertex (a : ℝ) : ℝ :=
  (a + 1) * (4 - 5 * a) / (a * (1 - a))

/-- A singleton with real part `(u - 5) / 4` realizes the prescribed
squared sum for a repeated-coordinate torus point. -/
noncomputable def symmetricSingletonPhase (u : ℝ) : ℂ :=
  ⟨(u - 5) / 4, Real.sqrt (1 - ((u - 5) / 4) ^ 2)⟩

theorem symmetricSingletonPhase_norm {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 9) :
    ‖symmetricSingletonPhase u‖ = 1 := by
  have h₀ : 0 ≤ 1 - ((u - 5) / 4) ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 + (u - 5) / 4)
      (by linarith : 0 ≤ 1 - (u - 5) / 4)]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (u - 5) / 4 * ((u - 5) / 4) +
    Real.sqrt (1 - ((u - 5) / 4) ^ 2) * Real.sqrt (1 - ((u - 5) / 4) ^ 2) = 1 ^ 2
  nlinarith only [Real.sq_sqrt h₀]

theorem exists_repeated_product_one_sum {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 9) :
    ∃ r z : ℂ, ‖r‖ = 1 ∧ ‖z‖ = 1 ∧ r * r * z = 1 ∧ ‖r + r + z‖ ^ 2 = u := by
  let w := symmetricSingletonPhase u
  have hw : ‖w‖ = 1 := symmetricSingletonPhase_norm h₁ h₂
  obtain ⟨r, hr, hprod⟩ := exists_normalizing_rotation norm_one norm_one hw
  simp only [mul_one] at hprod
  refine ⟨r, r * w, hr, by simp [norm_mul, hr, hw], hprod, ?_⟩
  rw [show r + r + r * w = r * (2 + w) by ring, norm_mul, hr, one_mul, Complex.sq_norm]
  have hw' := Complex.sq_norm w
  rw [show ‖w‖ = 1 from hw, Complex.normSq_apply] at hw'
  have hre : w.re = (u - 5) / 4 := rfl
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_add]
  linear_combination -hw' + 4 * hre

/-- The scalar probe attains the discriminant upper parabola at every
feasible squared sum. -/
private theorem symmetricSingletonPhase_normSq (a : ℝ) {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 9) :
    Complex.normSq (symmetricQuadratic (a : ℂ) (-1) 1 1 (symmetricSingletonPhase u)) =
      -(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u + 27 * a * (a + 1) / 2 := by
  let w := symmetricSingletonPhase u
  have h := Complex.sq_norm w
  rw [show ‖w‖ = 1 from symmetricSingletonPhase_norm h₁ h₂, Complex.normSq_apply] at h
  have hw : u = 5 + 4 * w.re := by change u = 5 + 4 * ((u - 5) / 4); ring
  change Complex.normSq (symmetricQuadratic (a : ℂ) (-1) 1 1 w) = _
  rw [hw]
  simp only [symmetricQuadratic, Complex.normSq_apply, pow_succ, pow_zero, mul_one,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination -(a^2*w.re^2 + a^2*w.im^2 - 3*a^2 - 8*a*w.re + 4*a + 16) * h

theorem symmetricVertex_alpha : symmetricVertex alpha = Real.sqrt 13 - 2 := by
  unfold symmetricVertex
  apply (div_eq_iff (mul_ne_zero (by linarith only [alpha_bounds.1])
    (by linarith only [alpha_bounds.2]))).2
  unfold alpha
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by positivity)
  linear_combination ((Real.sqrt 13 - 11) / 36) * hs

theorem symmetricVertex_eventually :
    ∀ᶠ a in 𝓝 alpha, 0 < a ∧ a < 1 ∧ 1 < symmetricVertex a ∧ symmetricVertex a < 9 := by
  have ha₀ : 0 < alpha := by linarith only [alpha_bounds.1]
  have ha₁ : alpha < 1 := by linarith only [alpha_bounds.2]
  have hc : ContinuousAt symmetricVertex alpha := by
    unfold symmetricVertex
    apply ContinuousAt.div <;> first | fun_prop | exact mul_ne_zero ha₀.ne' (sub_ne_zero.mpr ha₁.ne.symm)
  have h₁ : 1 < symmetricVertex alpha := by rw [symmetricVertex_alpha]; linarith [sqrtThirteen_bounds.1]
  have h₂ : symmetricVertex alpha < 9 := by rw [symmetricVertex_alpha]; linarith [sqrtThirteen_bounds.2]
  have hI : ∀ᶠ a in 𝓝 alpha, 0 < a ∧ a < 1 := Ioo_mem_nhds ha₀ ha₁
  have hV : ∀ᶠ a in 𝓝 alpha, 1 < symmetricVertex a ∧ symmetricVertex a < 9 :=
    hc (Ioo_mem_nhds h₁ h₂)
  exact (hI.and hV).mono fun _ h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem symmetricVertex_normSq_attains {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (h₁ : 1 ≤ symmetricVertex a) (h₂ : symmetricVertex a ≤ 9) :
    Complex.normSq (symmetricQuadratic (a : ℂ) (-1) 1 1
      (symmetricSingletonPhase (symmetricVertex a))) = symmetricProfile a * (a + 1) ^ 2 := by
  rw [symmetricSingletonPhase_normSq a h₁ h₂]
  have h (u : ℝ) : symmetricProfile a * (a + 1) ^ 2 -
      (-(a * (1 - a)) / 2 * u ^ 2 + (a + 1) * (4 - 5 * a) * u + 27 * a * (a + 1) / 2) =
      a * (1 - a) / 2 * (u - symmetricVertex a) ^ 2 := by
    unfold symmetricProfile symmetricVertex
    field_simp [ha.ne', sub_ne_zero.mpr hb.ne.symm, show a + 1 ≠ 0 by linarith]
    ring
  have hv := h (symmetricVertex a)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at hv
  exact (sub_eq_zero.mp hv).symm

private theorem symmetricProfile_nonneg {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    0 ≤ symmetricProfile a := by
  have h := sub_pos.mpr hb
  unfold symmetricProfile
  positivity

/-- The real scalar norm along the parameterized complex polynomial family. -/
noncomputable def symmetricScalarNorm (a : ℝ) : ℝ :=
  (polydiskNorm (quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1)))).toReal

theorem symmetricScalarNorm_eq {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (h₁ : 1 ≤ symmetricVertex a) (h₂ : symmetricVertex a ≤ 9) :
    symmetricScalarNorm a = (a + 1) * Real.sqrt (symmetricProfile a) := by
  have hF := symmetricProfile_nonneg ha hb
  have ht : 0 ≤ (a + 1) * Real.sqrt (symmetricProfile a) := by positivity
  have hsquare : ((a + 1) * Real.sqrt (symmetricProfile a)) ^ 2 =
      symmetricProfile a * (a + 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hF, mul_comm]
  have h (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
      ‖symmetricQuadratic (a : ℂ) (-1) x y z‖ ≤ (a + 1) * Real.sqrt (symmetricProfile a) := by
    apply (sq_le_sq₀ (norm_nonneg _) ht).mp
    rw [Complex.sq_norm, hsquare]
    exact symmetricQuadratic_normSq_le_profile ha hb hx hy hz
  unfold symmetricScalarNorm
  rw [polydiskNorm_eq_torusNorm, torusNorm]
  suffices hEq : (⨆ x : Torus 3, ENNReal.ofReal
      ‖MvPolynomial.eval x.val (quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1)))‖) =
      ENNReal.ofReal ((a + 1) * Real.sqrt (symmetricProfile a)) by
    rw [hEq, ENNReal.toReal_ofReal ht]
  apply le_antisymm
  · refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [eval_symmetricCoefficients]
    exact h _ _ _ (x.property 0) (x.property 1) (x.property 2)
  · let x : Torus 3 := ⟨![1, 1, symmetricSingletonPhase (symmetricVertex a)], by
      intro i
      fin_cases i
      · exact norm_one
      · exact norm_one
      · exact symmetricSingletonPhase_norm h₁ h₂⟩
    have hx : ‖MvPolynomial.eval x.val
        (quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1)))‖ =
        (a + 1) * Real.sqrt (symmetricProfile a) := by
      rw [eval_symmetricCoefficients]
      apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
      rw [Complex.sq_norm, hsquare]
      exact symmetricVertex_normSq_attains ha hb h₁ h₂
    rw [← hx]
    exact le_iSup (fun x : Torus 3 => ENNReal.ofReal
      ‖MvPolynomial.eval x.val (quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1)))‖) x

theorem symmetricScalarNorm_profile_eventually :
    ∀ᶠ a in 𝓝 alpha, symmetricScalarNorm a ^ 2 / (a + 1) ^ 2 = symmetricProfile a := by
  filter_upwards [symmetricVertex_eventually] with a ha
  rw [symmetricScalarNorm_eq ha.1 ha.2.1 ha.2.2.1.le ha.2.2.2.le, mul_pow,
    Real.sq_sqrt (symmetricProfile_nonneg ha.1 ha.2.1)]
  field_simp [show a + 1 ≠ 0 by linarith only [ha.1]]

theorem symmetricProfile_hasDerivAt {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    HasDerivAt symmetricProfile
      (2 * (a - 2) ^ 2 * (3 * a ^ 2 - a - 1) / (a ^ 2 * (a - 1) ^ 2 * (a + 1) ^ 2)) a := by
  have ha₁ : 1 - a ≠ 0 := sub_ne_zero.mpr hb.ne.symm
  have hadd : a + 1 ≠ 0 := by linarith
  have h := hasDerivAt_id a
  have h₁ := (h.const_mul 27).div ((h.add_const 1).const_mul 2)
    (mul_ne_zero (by norm_num) hadd)
  have h₂ := (((hasDerivAt_const a (4 : ℝ)).sub (h.const_mul 5)).pow 2).div
    ((h.const_mul 2).mul ((hasDerivAt_const a (1 : ℝ)).sub h))
    (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') ha₁)
  convert h₁.add h₂ using 1
  dsimp
  field_simp [ha.ne', ha₁, hadd, sub_ne_zero.mpr hb.ne]
  ring

theorem symmetricProfile_hasDerivAt_alpha : HasDerivAt symmetricProfile 0 alpha := by
  have h := symmetricProfile_hasDerivAt
    (by linarith only [alpha_bounds.1] : 0 < alpha) (by linarith only [alpha_bounds.2])
  simpa only [alpha_quadratic, mul_zero, zero_div] using h

theorem symmetricScalarNorm_hasDerivAt_alpha :
    HasDerivAt symmetricScalarNorm (symmetricScalarNorm alpha / (alpha + 1)) alpha := by
  have hF : 0 < symmetricProfile alpha := by
    rw [symmetricProfile_alpha]
    exact div_pos (by norm_num) (pow_pos gamma_pos 2)
  have h := ((hasDerivAt_id alpha).add_const 1).mul
    (symmetricProfile_hasDerivAt_alpha.sqrt hF.ne')
  have heq : symmetricScalarNorm =ᶠ[𝓝 alpha]
      fun a => (a + 1) * Real.sqrt (symmetricProfile a) := by
    filter_upwards [symmetricVertex_eventually] with a ha
    exact symmetricScalarNorm_eq ha.1 ha.2.1 ha.2.2.1.le ha.2.2.2.le
  have hα := heq.eq_of_nhds
  change symmetricScalarNorm alpha = (alpha + 1) * Real.sqrt (symmetricProfile alpha) at hα
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp [hα]
  field_simp [show alpha + 1 ≠ 0 by linarith only [alpha_bounds.1]]

private def profileDenominator (a : ℝ) : ℝ := 2 * a * (1 - a) * (a + 1)

private theorem profileDenominator_pos {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    0 < profileDenominator a :=
  mul_pos (mul_pos (mul_pos (by norm_num) ha) (sub_pos.mpr hb)) (by linarith)

private theorem symmetricProfile_clear {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    symmetricProfile a * profileDenominator a =
      27 * a ^ 2 * (1 - a) + (4 - 5 * a) ^ 2 * (a + 1) := by
  unfold symmetricProfile profileDenominator
  field_simp [ha.ne', sub_ne_zero.mpr hb.ne.symm, show a + 1 ≠ 0 by linarith]
  ring

/-- The vertex profile has a strict minimum at the equilateral parameter. -/
theorem symmetricProfile_alpha_lt {a : ℝ} (ha : 0 < a) (hb : a < 1) (hne : a ≠ alpha) :
    symmetricProfile alpha < symmetricProfile a := by
  have hα₀ : 0 < alpha := by linarith only [alpha_bounds.1]
  have hα₁ : alpha < 1 := by linarith only [alpha_bounds.2]
  have h : (symmetricProfile a - symmetricProfile alpha) * profileDenominator a *
      profileDenominator alpha = (a - alpha) ^ 2 * ((64 * alpha - 32) + (40 - 44 * alpha) * a) := by
    calc
      _ = (symmetricProfile a * profileDenominator a) * profileDenominator alpha -
          (symmetricProfile alpha * profileDenominator alpha) * profileDenominator a := by ring
      _ = _ := by
        rw [symmetricProfile_clear ha hb, symmetricProfile_clear hα₀ hα₁]
        unfold profileDenominator
        linear_combination (8 * (a - alpha) * (a - 2) ^ 2) * alpha_quadratic
  have hg : 0 < (64 * alpha - 32) + (40 - 44 * alpha) * a :=
    add_pos_of_pos_of_nonneg (by linarith only [alpha_bounds.1])
      (mul_nonneg (by linarith only [alpha_bounds.2]) ha.le)
  have hpos := mul_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hne)) hg
  rw [← h] at hpos
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left hpos (profileDenominator_pos hα₀ hα₁).le)
    (profileDenominator_pos ha hb).le)

theorem symmetricRatio_lt_of_feasible_vertex {a : ℝ} (ha : 1 / 2 < a) (hb : a < 1)
    (h₁ : 1 ≤ symmetricVertex a) (h₂ : symmetricVertex a ≤ 9) (hne : a ≠ alpha) :
    let p := quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1))
    schurAglerNorm p / polydiskNorm p < ENNReal.ofReal gamma := by
  dsimp
  have ha₀ : 0 < a := by linarith
  have hF := symmetricProfile_alpha_lt ha₀ hb hne
  rw [symmetricProfile_alpha] at hF
  have hFp : 0 < symmetricProfile a := (div_pos (by norm_num) (pow_pos gamma_pos 2)).trans hF
  have hd : 0 < (a + 1) * Real.sqrt (symmetricProfile a) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 hFp)
  have hnorm : polydiskNorm (quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1))) =
      ENNReal.ofReal ((a + 1) * Real.sqrt (symmetricProfile a)) := by
    rw [← symmetricScalarNorm_eq ha₀ hb h₁ h₂, symmetricScalarNorm, ENNReal.ofReal_toReal]
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top _).ne
  have hminus : ‖(a : ℂ) + 2 * -1‖ = 2 - a := by
    rw [show (a : ℂ) + 2 * -1 = ((a - 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hplus : ‖(a : ℂ) - -1‖ = a + 1 := by
    rw [show (a : ℂ) - -1 = ((a + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [symmetricPolynomial_schurAgler_eq, hminus, hplus, max_eq_right (by linarith), hnorm,
    ← ENNReal.ofReal_div_of_pos hd]
  apply (ENNReal.ofReal_lt_ofReal_iff gamma_pos).2
  apply (div_lt_iff₀ hd).2
  have hsg : 3 < gamma * Real.sqrt (symmetricProfile a) := by
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg gamma_pos.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hFp.le]
    rw [div_lt_iff₀ (pow_pos gamma_pos 2), mul_comm] at hF
    norm_num
    exact hF
  linarith only [mul_lt_mul_of_pos_left hsg (show 0 < a + 1 by linarith)]

theorem symmetricRatio_eventually :
    ∀ᶠ a : ℝ in 𝓝 alpha,
      let p := quadraticPolynomial (symmetricCoefficients (a : ℂ) (-1))
      schurAglerNorm p / polydiskNorm p ≤ ENNReal.ofReal gamma ∧
        (schurAglerNorm p / polydiskNorm p = ENNReal.ofReal gamma ↔ a = alpha) := by
  have h₀ : ∀ᶠ a in 𝓝 alpha, 1 / 2 < a :=
    Ioi_mem_nhds (by linarith only [alpha_bounds.1])
  filter_upwards [symmetricVertex_eventually, h₀] with a ha ha₀
  dsimp
  by_cases he : a = alpha
  · subst a
    rw [← equilateralPolynomial, equilateralPolynomial_polydiskRatio]
    simp
  · have h := symmetricRatio_lt_of_feasible_vertex ha₀ ha.2.1 ha.2.2.1.le ha.2.2.2.le he
    exact ⟨h.le, ⟨fun h' => (h.ne h').elim, fun he' => (he he').elim⟩⟩

end Tridisk
