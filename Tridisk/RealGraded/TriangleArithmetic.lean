import Tridisk.Foundations.Constants

/-! Scalar estimates for the two positive triangle regimes. -/

namespace Tridisk.RealGraded

theorem reciprocal_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a + b) ≤ 1 / a + 1 / b := by
  apply (div_le_iff₀ (by positivity : 0 < a + b)).2
  field_simp [ha.ne', hb.ne']
  apply (le_div_iff₀ (mul_pos ha hb)).2
  nlinarith only [sq_nonneg (a - b)]

theorem triangle_mass_small {E : ℝ} (hE : 2 < E) (hU : E ≤ 11 / 5) :
    1 ≤ E - 1 ∧ E - 1 ≤ gamma := by
  constructor <;> linarith [gamma_bounds.1]

noncomputable def triangleL : ℝ := 2 * Real.sqrt 13 + 5
noncomputable def triangleScale : ℝ := Real.sqrt (2 + 2 * Real.sqrt 13) / 3
noncomputable def triangleKappa : ℝ := (triangleL + 1) / (2 * triangleL)
noncomputable def triangleShift (y : ℝ) : ℝ :=
  (2 - (triangleL - 1) * y) / (2 * Real.sqrt triangleL)

theorem triangleL_pos : 0 < triangleL := by unfold triangleL; positivity
theorem triangleScale_pos : 0 < triangleScale := by unfold triangleScale; positivity
theorem triangleKappa_pos : 0 < triangleKappa := by
  unfold triangleKappa
  have := triangleL_pos
  positivity

theorem triangle_sqrtL_lower : 3494 / 1000 < Real.sqrt triangleL := by
  apply (Real.lt_sqrt (by norm_num)).2
  unfold triangleL
  linarith [sqrtThirteen_bounds.1]

theorem triangle_shift_abs {y : ℝ} (hy : 1 / 5 ≤ y) (hY : y ≤ 1 / 4) :
    |triangleShift y| < 23 / 200 := by
  have hL₁ : 12211 / 1000 ≤ triangleL := by
    unfold triangleL
    linarith [sqrtThirteen_bounds.1]
  have hL₂ : triangleL ≤ 122112 / 10000 := by
    unfold triangleL
    linarith [sqrtThirteen_bounds.2]
  have hmin : 11211 / 5000 ≤ (triangleL - 1) * y := by
    have hh := mul_le_mul
      (show (11211 : ℝ) / 1000 ≤ triangleL - 1 by linarith) hy (by norm_num)
      (show 0 ≤ triangleL - 1 by linarith)
    linarith only [hh]
  have hmax : (triangleL - 1) * y ≤ 28028 / 10000 := by
    have hh := mul_le_mul (show triangleL - 1 ≤ (112112 : ℝ) / 10000 by linarith)
      hY (by linarith) (by norm_num)
    linarith only [hh]
  have hs := triangle_sqrtL_lower
  rw [triangleShift, abs_div, abs_of_pos (show 0 < 2 * Real.sqrt triangleL by linarith)]
  apply (div_lt_iff₀ (by linarith : 0 < 2 * Real.sqrt triangleL)).2
  rw [abs_lt]
  constructor <;> linarith only [hs, hmin, hmax]

/-- Pointwise estimate used in the upper bound for the total mass. -/
theorem triangle_point_mass {e u s : ℝ} (he : 0 < e) :
    2 * s * Real.sqrt (e ^ 2 + u ^ 2) ≤ (s ^ 2 + 1) * e + u ^ 2 / e := by
  have h := sq_nonneg (s * e - Real.sqrt (e ^ 2 + u ^ 2))
  have hsq := Real.sq_sqrt (show 0 ≤ e ^ 2 + u ^ 2 by positivity)
  have hh : 2 * s * Real.sqrt (e ^ 2 + u ^ 2) * e ≤
      (((s ^ 2 + 1) * e + u ^ 2 / e) * e) := by
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    calc
      _ = 2 * (s * e * Real.sqrt (e ^ 2 + u ^ 2)) := by ring
      _ ≤ (s * e) ^ 2 + Real.sqrt (e ^ 2 + u ^ 2) ^ 2 := by nlinarith only [h]
      _ = _ := by rw [hsq]; ring
  exact le_of_mul_le_mul_right hh he

theorem triangle_point_error {e u : ℝ} (he : 1 / 5 ≤ e) (hu : |u| < 23 / 200) :
    let eps := Real.sqrt (e ^ 2 + u ^ 2) - e
    0 ≤ eps ∧ eps < 1 / 28 := by
  have he' : 0 ≤ e := by linarith
  dsimp
  constructor
  · exact sub_nonneg.mpr ((Real.le_sqrt he' (by positivity)).2 (by linarith [sq_nonneg u]))
  · have hu' : u ^ 2 < ((23 : ℝ) / 200) ^ 2 := by
      rw [← sq_abs u]
      exact pow_lt_pow_left₀ hu (abs_nonneg u) (by decide)
    have heps : e ^ 2 + u ^ 2 < (e + 1 / 28) ^ 2 := by
      nlinarith only [he, hu']
    have ht : Real.sqrt (e ^ 2 + u ^ 2) < e + 1 / 28 :=
      (Real.sqrt_lt (by positivity) (by linarith)).2 heps
    linarith


theorem triangle_scale_sq : triangleScale ^ 2 = (2 + 2 * Real.sqrt 13) / 9 := by
  unfold triangleScale
  rw [div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem triangle_shift_sq (y : ℝ) :
    triangleShift y ^ 2 = (2 - (triangleL - 1) * y) ^ 2 / (4 * triangleL) := by
  unfold triangleShift
  rw [div_pow, mul_pow, Real.sq_sqrt triangleL_pos.le]
  norm_num

theorem triangle_mass_cap_identity :
    triangleKappa * (1 + Real.sqrt 13) / (2 * triangleScale) = gamma := by
  have h1 : 0 ≤ triangleKappa * (1 + Real.sqrt 13) / (2 * triangleScale) := by
    have := triangleKappa_pos
    have := triangleScale_pos
    positivity
  have h2 : gamma ^ 2 = (triangleKappa * (1 + Real.sqrt 13) / (2 * triangleScale)) ^ 2 := by
    rw [gamma_sq, div_pow, mul_pow (2 : ℝ), triangle_scale_sq, triangleKappa, mul_pow, div_pow,
      mul_pow (2 : ℝ)]
    have h0 := triangleL_pos
    have hR : 0 < 2 + 2 * Real.sqrt 13 := by positivity
    field_simp [h0.ne', hR.ne']
    unfold triangleL
    linear_combination -(8 * (Real.sqrt 13 + 1) * (35 * Real.sqrt 13 + 101)) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq gamma_pos.le (by simpa only [pow_two] using h2.ge))
    (nonneg_le_nonneg_of_sq_le_sq h1 (by simpa only [pow_two] using h2.le))

theorem triangle_mass_bracket {y : ℝ} (hy : 1 / 5 ≤ y) (hY : y ≤ 1 / 4) :
    (triangleScale ^ 2 + 1) * (2 + y) + triangleShift y ^ 2 / y ≤ 1 + Real.sqrt 13 := by
  let r := Real.sqrt 13
  have hL := triangleL_pos
  have hy0 : 0 < y := by linarith
  have hid :
      ((triangleScale ^ 2 + 1) * (2 + y) + triangleShift y ^ 2 / y - (1 + r)) * y =
        (y - 1 / 4) * ((52 + 20 * r) * y - 4 * (2 * r - 5)) / 27 := by
    rw [triangle_scale_sq, triangle_shift_sq]
    field_simp [hL.ne', hy0.ne']
    unfold r triangleL
    linear_combination -(144 * y * (y + 2)^2) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hb : 0 ≤ (52 + 20 * r) * y - 4 * (2 * r - 5) := by
    have hr := sqrtThirteen_bounds
    have := mul_le_mul_of_nonneg_left hy (show 0 ≤ 52 + 20 * r by dsimp [r]; positivity)
    dsimp [r] at *
    linarith only [this, hr.2]
  have hn : (y - 1 / 4) * ((52 + 20 * r) * y - 4 * (2 * r - 5)) / 27 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hY) hb)
      (by norm_num)
  rw [← hid] at hn
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hn hy0)

theorem triangle_mass_large (e : Fin 3 → ℝ) {y : ℝ} (hy : 1 / 5 ≤ y) (hY : y ≤ 1 / 4)
    (he : ∀ i, 0 < e i) (hE : ∑ i, e i = 2 + y)
    (hrecip : ∑ i, 1 / e i ≤ 1 / y) :
    triangleKappa * (∑ i, Real.sqrt (e i ^ 2 + triangleShift y ^ 2)) ≤ gamma := by
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    triangle_point_mass (u := triangleShift y) (s := triangleScale) (he i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv] at hh
  have hg : 2 * triangleScale * (∑ i, Real.sqrt (e i ^ 2 + triangleShift y ^ 2)) ≤
      1 + Real.sqrt 13 := by
    have hh' :
        2 * triangleScale * (∑ i, Real.sqrt (e i ^ 2 + triangleShift y ^ 2)) ≤
          (triangleScale ^ 2 + 1) * (2 + y) + triangleShift y ^ 2 / y := by
      rw [← hE, div_eq_mul_inv]
      have hmass : 2 * triangleScale * (∑ i, Real.sqrt (e i ^ 2 + triangleShift y ^ 2)) ≤
          (triangleScale ^ 2 + 1) * (∑ i, e i) + triangleShift y ^ 2 * ∑ i, (e i)⁻¹ := hh
      have hrec : ∑ i, (e i)⁻¹ ≤ y⁻¹ := by simpa [one_div] using hrecip
      exact hmass.trans (add_le_add_left (mul_le_mul_of_nonneg_left hrec (sq_nonneg _)) _)
    exact hh'.trans (triangle_mass_bracket hy hY)
  rw [← triangle_mass_cap_identity]
  apply (le_div_iff₀ (by have := triangleScale_pos; positivity)).2
  calc
    _ = triangleKappa * (2 * triangleScale * ∑ i, Real.sqrt (e i ^ 2 + triangleShift y ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg triangleKappa_pos.le

theorem triangle_coordinate_bound {a b c y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hy : 0 < y) (hE : a + b + c = 2 + y)
    (hrecip : 1 / a + 1 / b + 1 / c ≤ 1 / y) :
    (a - (1 - y)) ^ 2 ≤ 1 - 4 * y := by
  have h1 : 1 / a + 4 / (b + c) ≤ 1 / y := by linarith [reciprocal_pair hb hc]
  have h2 : 0 < b + c := by positivity
  have h3 : (b + c + 4 * a) / (a * (b + c)) ≤ 1 / y := by
    convert h1 using 1; field_simp [ha.ne', h2.ne']
  have h4 := (div_le_div_iff₀ (mul_pos ha h2) hy).1 h3
  rw [show b + c = 2 + y - a by linarith] at h4
  nlinarith only [h4]

theorem triangle_offDiag_bound {e y : ℝ} (hy : 1 / 5 ≤ y) (hY : y ≤ 1 / 4)
    (he : (e - (1 - y)) ^ 2 ≤ 1 - 4 * y) :
    |e - 1 - y| < 17 / 20 := by
  have ht : 0 ≤ (17 : ℝ) / 20 - 2 * y := by linarith
  have hs : 1 - 4 * y < ((17 : ℝ) / 20 - 2 * y) ^ 2 := by
    nlinarith only [hy, sq_nonneg (y - 1 / 5)]
  have hb : |e - (1 - y)| < (17 : ℝ) / 20 - 2 * y := by
    apply lt_of_pow_lt_pow_left₀ 2 ht
    rw [sq_abs]
    exact he.trans_lt hs
  rw [abs_lt] at hb ⊢
  constructor <;> linarith only [hb.1, hb.2, hy]

end Tridisk.RealGraded
