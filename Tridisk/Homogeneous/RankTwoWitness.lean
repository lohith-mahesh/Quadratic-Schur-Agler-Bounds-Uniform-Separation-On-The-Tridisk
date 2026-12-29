import Tridisk.Homogeneous.EquilateralOrbit
import Mathlib.Data.Matrix.Rank

/-! The exact rank-two tridisk witness and the conditional coarse bound
at a torus point with real leading coordinates. -/

namespace Tridisk

open scoped ENNReal Matrix
open ComplexConjugate

/-- The coefficient matrix of the unnormalized rank-two witness. -/
def rankTwoCoefficients : Matrix (Fin 3) (Fin 3) ℂ :=
  symmetricCoefficients 2 (-1)

noncomputable def rankTwoPolynomial : Polynomial 3 := quadraticPolynomial rankTwoCoefficients

/-- The first two columns span all columns, and the leading principal
minor has a left and right inverse. -/
theorem rankTwoCoefficients_rank : rankTwoCoefficients.rank = 2 := by
  let U : Matrix (Fin 3) (Fin 2) ℂ := !![2, -1; -1, 2; -1, -1]
  let V : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, -1; 0, 1, -1]
  let L : Matrix (Fin 2) (Fin 3) ℂ := !![2 / 3, 1 / 3, 0; 1 / 3, 2 / 3, 0]
  let R : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]
  have h : rankTwoCoefficients = U * V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (disch := decide) [rankTwoCoefficients, symmetricCoefficients, U, V,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) = L * rankTwoCoefficients * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (disch := decide) [rankTwoCoefficients, symmetricCoefficients, L, R,
        Matrix.mul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left U V).trans U.rank_le_width
  · have h₀ : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank ≤ rankTwoCoefficients.rank := by
      rw [hI]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    simpa using h₀

private theorem symmetricValue_two_norm_le {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hp : x * y * z = 1) :
    ‖symmetricValue 2 (x + y + z)‖ ≤ 8 := by
  let s := x + y + z
  change ‖symmetricValue 2 s‖ ≤ 8
  by_cases h : 1 ≤ ‖s‖
  · have ht : ‖s‖ ≤ 3 := by
      calc
        _ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
          (norm_add_le (x + y) z).trans (add_le_add_right (norm_add_le x y) _)
        _ = 3 := by rw [hx, hy, hz]; norm_num
    have h₁ : 1 ≤ ‖s‖ ^ 2 := by
      simpa only [one_pow] using (sq_le_sq₀ zero_le_one (norm_nonneg s)).2 h
    have h₂ : ‖s‖ ^ 2 ≤ 9 := by
      calc
        _ ≤ (3 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 ht
        _ = 9 := by norm_num
    have h₃ := symmetricValue_normSq_le (by norm_num : (0 : ℝ) ≤ 2) hx hy hz hp
    change Complex.normSq (symmetricValue 2 s) ≤ _ at h₃
    rw [← Complex.sq_norm, ← Complex.sq_norm] at h₃
    have h₄ : ‖symmetricValue 2 s‖ ^ 2 ≤ (9 - ‖s‖ ^ 2) ^ 2 := by nlinarith only [h₃]
    have h₅ := (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr h₂)).mp h₄
    linarith only [h₁, h₅]
  · have hs : ‖s‖ ≤ 1 := le_of_not_ge h
    have hw : symmetricValue 2 s = 2 * s ^ 2 - 6 * conj s := by
      unfold symmetricValue
      push_cast
      ring
    rw [hw]
    calc
      _ ≤ ‖(2 : ℂ) * s ^ 2‖ + ‖(6 : ℂ) * conj s‖ := norm_sub_le _ _
      _ = 2 * ‖s‖ ^ 2 + 6 * ‖s‖ := by norm_num [norm_mul, norm_pow]
      _ ≤ 8 := by linarith only [hs, pow_le_one₀ (norm_nonneg s) hs (n := 2)]

theorem rankTwoQuadratic_torus_bound {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) : ‖symmetricQuadratic 2 (-1) x y z‖ ≤ 8 := by
  obtain ⟨r, hr, hp⟩ := exists_normalizing_rotation hx hy hz
  have hxr : ‖r * x‖ = 1 := by simp [norm_mul, hr, hx]
  have hyr : ‖r * y‖ = 1 := by simp [norm_mul, hr, hy]
  have hzr : ‖r * z‖ = 1 := by simp [norm_mul, hr, hz]
  have h := symmetricValue_two_norm_le hxr hyr hzr hp
  rw [← symmetricQuadratic_of_product_one 2 hxr hyr hzr hp, Complex.ofReal_ofNat,
    symmetricQuadratic_rotation, norm_mul, norm_pow, hr, one_pow, one_mul] at h
  exact h

theorem rankTwoPolynomial_polydiskNorm : polydiskNorm rankTwoPolynomial = 8 := by
  rw [polydiskNorm_eq_torusNorm, torusNorm]
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · rw [rankTwoPolynomial, rankTwoCoefficients, eval_symmetricCoefficients, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal
      (rankTwoQuadratic_torus_bound (z.property 0) (z.property 1) (z.property 2))
  · let z : Torus 3 := ⟨![1, 1, -1], by intro i; fin_cases i <;> simp⟩
    have h := le_iSup (fun z : Torus 3 => ENNReal.ofReal
      ‖MvPolynomial.eval z.val rankTwoPolynomial‖) z
    have hz : MvPolynomial.eval z.val rankTwoPolynomial = 8 := by
      rw [rankTwoPolynomial, rankTwoCoefficients, eval_symmetricCoefficients]
      change symmetricQuadratic 2 (-1) 1 1 (-1) = 8
      norm_num [symmetricQuadratic]
    simpa [hz] using h

theorem rankTwoPolynomial_schurAglerNorm : schurAglerNorm rankTwoPolynomial = 9 := by
  rw [rankTwoPolynomial, rankTwoCoefficients, symmetricPolynomial_schurAgler_eq]
  norm_num [show (2 : ℂ) + 2 * -1 = 0 by norm_num, show (2 : ℂ) - -1 = 3 by norm_num]

theorem rankTwoPolynomial_ratio :
    schurAglerNorm rankTwoPolynomial / polydiskNorm rankTwoPolynomial = 9 / 8 := by
  rw [rankTwoPolynomial_schurAglerNorm, rankTwoPolynomial_polydiskNorm]

noncomputable def normalizedRankTwoPolynomial : Polynomial 3 :=
  MvPolynomial.C (1 / 9 : ℂ) * rankTwoPolynomial

/-- The normalized witness has the same coefficient rank. -/
theorem normalizedRankTwoPolynomial_rank :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A.rank = 2 ∧ quadraticPolynomial A = normalizedRankTwoPolynomial := by
  refine ⟨(1 / 9 : ℂ) • rankTwoCoefficients, ?_, ?_⟩
  · rw [Matrix.smul_eq_diagonal_mul, Matrix.rank_mul_eq_right_of_isUnit_det, rankTwoCoefficients_rank]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · simp only [normalizedRankTwoPolynomial, rankTwoPolynomial, quadraticPolynomial,
      Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem normalizedRankTwoPolynomial_norms :
    schurAglerNorm normalizedRankTwoPolynomial = 1 ∧
      polydiskNorm normalizedRankTwoPolynomial = 8 / 9 := by
  rw [normalizedRankTwoPolynomial, schurAglerNorm_const_mul, polydiskNorm_const_mul,
    rankTwoPolynomial_schurAglerNorm, rankTwoPolynomial_polydiskNorm]
  have h : ENNReal.ofReal ‖(1 / 9 : ℂ)‖ = (9 : ℝ≥0∞)⁻¹ := by
    rw [norm_div, norm_one, show ‖(9 : ℂ)‖ = 9 by norm_num, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h]
  constructor
  · exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · rw [div_eq_mul_inv, mul_comm]

/-- The scalar estimate at a real-leading point of the triangle path.
This assumes such a point has been found; it does not produce the path. -/
theorem realLeading_coarse_bound (r s t : ℝ) (z : ℂ) (ht : 0 ≤ t)
    (hunit : r ^ 2 + s ^ 2 + ‖z‖ ^ 2 = 1) :
    1 - (1 + t) * ‖z‖ ^ 2 ≤ ‖(r : ℂ) ^ 2 + (s : ℂ) ^ 2 + (t : ℂ) * z ^ 2‖ := by
  have h : ‖(r : ℂ) ^ 2 + (s : ℂ) ^ 2‖ = r ^ 2 + s ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h' := norm_sub_le ((r : ℂ) ^ 2 + (s : ℂ) ^ 2 + (t : ℂ) * z ^ 2) ((t : ℂ) * z ^ 2)
  rw [add_sub_cancel_right, h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    norm_pow] at h'
  linarith only [hunit, h']

theorem realLeading_rankTwo_bound (r s : ℝ) (z : ℂ)
    (hunit : r ^ 2 + s ^ 2 + ‖z‖ ^ 2 = 1) (hz : ‖z‖ ≤ 1 / 3) :
    8 / 9 ≤ ‖(r : ℂ) ^ 2 + (s : ℂ) ^ 2‖ := by
  have hs : ‖z‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hz
  have hc := realLeading_coarse_bound r s 0 z le_rfl hunit
  norm_num at hc
  linarith only [hs, hc]

theorem polydiskNorm_coarse_of_realLeading (p : Polynomial 3) (w : Torus 3)
    (r s t : ℝ) (z : ℂ) (ht : 0 ≤ t) (hunit : r ^ 2 + s ^ 2 + ‖z‖ ^ 2 = 1)
    (h : MvPolynomial.eval w.val p = (r : ℂ) ^ 2 + (s : ℂ) ^ 2 + (t : ℂ) * z ^ 2) :
    ENNReal.ofReal (1 - (1 + t) * ‖z‖ ^ 2) ≤ polydiskNorm p := by
  rw [polydiskNorm_eq_torusNorm]
  have hw := le_iSup (fun x : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval x.val p‖) w
  rw [h] at hw
  exact (ENNReal.ofReal_le_ofReal (realLeading_coarse_bound r s t z ht hunit)).trans hw

end Tridisk
