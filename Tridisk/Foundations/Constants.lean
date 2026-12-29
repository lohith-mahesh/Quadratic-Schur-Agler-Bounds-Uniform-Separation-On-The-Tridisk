import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Exact constants and algebraic comparisons used in the tridisk bounds. -/

namespace Tridisk

noncomputable def alpha : ℝ := (1 + Real.sqrt 13) / 6
noncomputable def gamma : ℝ := Real.sqrt ((35 + 13 * Real.sqrt 13) / 54)
noncomputable def upperBound : ℝ := (1 - 1 / 38000) * (3 * Real.sqrt 3 / 4)

theorem sqrtThirteen_bounds :
    (36055 : ℝ) / 10000 < Real.sqrt 13 ∧ Real.sqrt 13 < 36056 / 10000 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem alpha_bounds : (3 : ℝ) / 4 < alpha ∧ alpha < 4 / 5 := by
  unfold alpha
  constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]

theorem alpha_quadratic : 3 * alpha ^ 2 - alpha - 1 = 0 := by
  unfold alpha
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]

theorem gamma_pos : 0 < gamma := by
  unfold gamma
  positivity

theorem gamma_sq : gamma ^ 2 = (35 + 13 * Real.sqrt 13) / 54 := by
  unfold gamma
  exact Real.sq_sqrt (by positivity)

theorem gamma_bounds : (12313 : ℝ) / 10000 < gamma ∧ gamma < 12314 / 10000 := by
  unfold gamma
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    nlinarith only [sqrtThirteen_bounds.1]
  · apply (Real.sqrt_lt (by positivity) (by norm_num)).2
    nlinarith only [sqrtThirteen_bounds.2]

theorem gamma_sq_alpha : gamma ^ 2 = (11 + 39 * alpha) / 27 := by
  rw [gamma_sq, alpha]
  ring

/-- Normalized vertex expression for the symmetric quadratic family near alpha. -/
noncomputable def symmetricProfile (a : ℝ) : ℝ :=
  27 * a / (2 * (a + 1)) + (4 - 5 * a) ^ 2 / (2 * a * (1 - a))

theorem symmetricProfile_alpha : symmetricProfile alpha = 9 / gamma ^ 2 := by
  have ha0 : alpha ≠ 0 := by linarith only [alpha_bounds.1]
  have ha1 : alpha ≠ 1 := by linarith only [alpha_bounds.2]
  have hp : alpha + 1 ≠ 0 := by linarith only [alpha_bounds.1]
  have hq : 39 * alpha + 11 ≠ 0 := by linarith only [alpha_bounds.1]
  have hq' : 11 + 39 * alpha ≠ 0 := by linarith only [alpha_bounds.1]
  have hid :
      symmetricProfile alpha - 9 / ((11 + 39 * alpha) / 27) =
      (alpha - 11) * (13 * alpha - 8) * (3 * alpha ^ 2 - alpha - 1) /
        (alpha * (alpha - 1) * (alpha + 1) * (39 * alpha + 11)) := by
    unfold symmetricProfile
    field_simp [ha0, hp, hq, hq', sub_ne_zero.mpr ha1, sub_ne_zero.mpr ha1.symm]
    ring
  rw [alpha_quadratic, mul_zero, zero_div, ← gamma_sq_alpha] at hid
  exact sub_eq_zero.mp hid

theorem rankTwo_lt_gamma : (9 : ℝ) / 8 < gamma := by
  linarith only [gamma_bounds.1]

theorem saturatedLinear_lt_gamma : (461 : ℝ) / 380 < gamma := by
  linarith only [gamma_bounds.1]

theorem covarianceCap_lt_gamma : (121 : ℝ) / 100 < gamma := by
  linarith only [gamma_bounds.1]

/-- Exact enclosure of the displayed decimal approximation to the upper bound. -/
theorem upperBound_display_bounds :
    (129900392046 : ℝ) / 10 ^ 11 < upperBound ∧
    upperBound < 129900392047 / 10 ^ 11 := by
  have hlo : (1732050807568877 : ℝ) / 10 ^ 15 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 3 < (1732050807568878 : ℝ) / 10 ^ 15 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold upperBound
  constructor <;> linarith only [hlo, hhi]

theorem upperBound_bounds :
    (12990039 : ℝ) / 10000000 < upperBound ∧ upperBound < 12990040 / 10000000 := by
  constructor
  · linarith only [upperBound_display_bounds.1]
  · linarith only [upperBound_display_bounds.2]

theorem gamma_lt_upperBound : gamma < upperBound := by
  linarith only [gamma_bounds.2, upperBound_bounds.1]

theorem upperBound_lt_freeBound : upperBound < 3 * Real.sqrt 3 / 4 := by
  unfold upperBound
  exact mul_lt_of_lt_one_left (by positivity) (by norm_num)

theorem dominantConstant_threshold :
    (((37 : ℝ) / 40) + ((37 : ℝ) / 40) ^ 3) / 2 = 109853 / 128000 := by
  norm_num

theorem dominantConstant_linearRatio {u : ℝ} (hu : 37 / 40 ≤ u) :
    2 * (1 - u ^ 2) / (u * Real.sqrt (1 + u ^ 2)) < gamma - 1 := by
  have hu0 : 0 < u := by linarith only [hu]
  have huSq : ((37 : ℝ) / 40) ^ 2 ≤ u ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ u + 37 / 40 by linarith only [hu])]
  have hs : (34 : ℝ) / 25 < Real.sqrt (1 + u ^ 2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    linarith only [huSq]
  have hpos : 0 < u * Real.sqrt (1 + u ^ 2) :=
    mul_pos hu0 (by linarith only [hs])
  have hrough : 2 * (1 - u ^ 2) / (u * Real.sqrt (1 + u ^ 2)) < 23 / 100 := by
    apply (div_lt_iff₀ hpos).2
    nlinarith only [hu, huSq, mul_lt_mul_of_pos_left hs hu0]
  linarith only [hrough, gamma_bounds.1]

/-- Right-hand side of the disk reduction estimate at fixed number of retained maps. -/
noncomputable def diskReductionBound (k : ℕ) (s : ℝ) : ℝ :=
  2 * (k : ℝ) * (1 / (9 / 20) - 9 / 20) * Real.sqrt s + 2 * s / (9 / 20) ^ (2 * k)

theorem fourMap_cutoff : diskReductionBound 4 (1 / 38000) < 106 / 1000 := by
  have hs : Real.sqrt (1 / 38000 : ℝ) < 1 / 194 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [diskReductionBound] at hs ⊢
  linarith only [hs]

theorem atMostThreeMap_cutoff {k : ℕ} (hk : k ≤ 3) :
    diskReductionBound k (1 / 475) < 997 / 1000 := by
  have hs : Real.sqrt (1 / 475 : ℝ) < 100 / 2179 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num at hs
  interval_cases k <;> norm_num [diskReductionBound] <;> linarith only [hs]

theorem saturatedLinear_scalarMax (t : ℝ) :
    t + 19 / 20 * (1 - t ^ 2) ≤ 461 / 380 := by
  nlinarith only [sq_nonneg (t - 10 / 19)]

theorem saturatedLinear_scalarMax_attained :
    (10 : ℝ) / 19 + 19 / 20 * (1 - ((10 : ℝ) / 19) ^ 2) = 461 / 380 := by
  norm_num

theorem covariance_scalarCap {x : ℝ} (hx : 7 / 10 ≤ x) :
    1 + x - x ^ 2 ≤ 121 / 100 := by
  nlinarith only [hx, sq_nonneg (x - 7 / 10)]

theorem nearFlat_scalarCap {mu : ℝ} (hmu : mu ≤ 1 / 10 ^ 18) :
    1 + 4 * (9 * mu + 3 * (65 / 1000000) + 6 * (64 / 10000)) < 1155 / 1000 := by
  linarith only [hmu]

/-- Reciprocal of the proposed scalar-to-operator norm ratio. -/
noncomputable def rho : ℝ := 1 / gamma

theorem rho_bounds : (812 / 1000 : ℝ) < rho ∧ rho < 813 / 1000 := by
  unfold rho
  constructor
  · apply (lt_div_iff₀ gamma_pos).2
    linarith only [gamma_bounds.2]
  · apply (div_lt_iff₀ gamma_pos).2
    linarith only [gamma_bounds.1]

theorem balancedProbe_threshold :
    rho < 2 * (9 / 16) / (1 + (9 / 16 : ℝ) ^ 2) := by
  linarith only [rho_bounds.2]

theorem balancedProbe_angleCap :
    2 - Real.sqrt 3 < (9 : ℝ) / 32 := by
  have h : (55 : ℝ) / 32 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h]

/-- Minimum side length in the normalized triangle argument. -/
noncomputable def triangleMinSide : ℝ := Real.sqrt ((1 - rho) / (1 + rho))

theorem triangleMinSide_sq_bounds :
    (1036 : ℝ) / 10000 < triangleMinSide ^ 2 ∧
    triangleMinSide ^ 2 < 104 / 1000 := by
  have h : 0 < 1 + gamma := by linarith only [gamma_pos]
  have hne : gamma ≠ 0 := ne_of_gt gamma_pos
  have hden : 1 + 1 / gamma ≠ 0 := by
    linarith only [one_div_pos.mpr gamma_pos]
  have heq : (1 - rho) / (1 + rho) = (gamma - 1) / (1 + gamma) := by
    unfold rho
    apply (div_eq_div_iff hden (ne_of_gt h)).2
    nlinarith only [div_mul_cancel₀ (1 : ℝ) hne]
  have hfrac : 0 ≤ (gamma - 1) / (1 + gamma) := by
    exact div_nonneg (by linarith only [gamma_bounds.1]) (le_of_lt h)
  rw [triangleMinSide, heq, Real.sq_sqrt hfrac]
  constructor
  · apply (lt_div_iff₀ h).2
    linarith only [gamma_bounds.1]
  · apply (div_lt_iff₀ h).2
    linarith only [gamma_bounds.2]

theorem triangleMinSide_pos : 0 < triangleMinSide := by
  have hne : triangleMinSide ≠ 0 := by
    intro hz
    have hlo := triangleMinSide_sq_bounds.1
    rw [hz] at hlo
    norm_num at hlo
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm

theorem triangleMinSide_lower : (321 : ℝ) / 1000 < triangleMinSide := by
  by_contra! h
  have hn : 0 ≤ triangleMinSide := le_of_lt triangleMinSide_pos
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (321 : ℝ) / 1000 + triangleMinSide by linarith only [hn]),
    triangleMinSide_sq_bounds.1]

theorem triangleMass_bounds {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 - (1 - 3 * triangleMinSide ^ 2) * d + triangleMinSide ^ 2 ≤ 0) :
    (221 : ℝ) / 1000 ≤ d ∧ d ≤ 468 / 1000 := by
  have hprod := mul_pos (show 0 < 3 * d + 1 by linarith only [hd])
    (sub_pos.mpr triangleMinSide_sq_bounds.1)
  have hq : d ^ 2 - (6892 / 10000) * d + 1036 / 10000 < 0 := by
    nlinarith only [h, hprod]
  constructor
  · by_contra! hlow
    nlinarith only [hq, sq_nonneg (d - 221 / 1000), hlow]
  · by_contra! hhigh
    nlinarith only [hq, sq_nonneg (d - 468 / 1000), hhigh]

/-- The quadratic lower envelope obtained from the curvature bound and the
bound on the mixed derivative at the center of the triangle rectangle. -/
theorem triangleCurvature_envelope {x s eps : ℝ} (hs : |s| ≤ 2 * eps) :
    s * x + 25 * x ^ 2 ≥ -(eps ^ 2) / 25 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  rcases le_total 0 x with hx | hx
  · nlinarith only [sq_nonneg (5 * x - eps / 5),
      mul_nonneg (show 0 ≤ s + 2 * eps by linarith only [hl]) hx]
  · nlinarith only [sq_nonneg (5 * x + eps / 5),
      mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr hx)]

theorem triangleCurvature_strict {eps : ℝ} (hpos : 0 < eps) (hcap : eps ≤ 35 / 1000) :
    0 < (3 / 1000 : ℝ) * eps - eps ^ 2 / 25 := by
  have h : 0 < (3 / 1000 : ℝ) - eps / 25 := by linarith only [hcap]
  nlinarith only [mul_pos hpos h]

end Tridisk
