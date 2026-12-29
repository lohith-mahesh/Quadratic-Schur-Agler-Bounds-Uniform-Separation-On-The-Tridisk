import Tridisk.Foundations.QuadraticVariational
import Tridisk.Foundations.TorusMaximum
import Tridisk.Homogeneous.EquilateralWitness

/-! Exact operator norms for complex permutation-symmetric tridisk quadratics. -/

namespace Tridisk

open scoped ENNReal

private theorem symmetricQuadratic_norm_le (a b x y z : ℂ) :
    ‖symmetricQuadratic a b x y z‖ ≤
      max ‖a + 2 * b‖ ‖a - b‖ * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  let m := max ‖a + 2 * b‖ ‖a - b‖
  let s := x + y + z
  let d := (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2
  have h : symmetricQuadratic a b x y z = ((a + 2 * b) * s ^ 2 + (a - b) * d) / 3 := by
    simp only [symmetricQuadratic, s, d]
    ring
  have hd : ‖d‖ ≤ ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := by
    rw [← norm_pow, ← norm_pow, ← norm_pow]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hnorm :
      ‖s‖ ^ 2 + (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) =
        3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, s]
    ring
  rw [h, norm_div]
  norm_num
  change ‖(a + 2 * b) * s ^ 2 + (a - b) * d‖ / 3 ≤ m * _
  apply (div_le_iff₀ (by norm_num : 0 < (3 : ℝ))).2
  calc
    ‖(a + 2 * b) * s ^ 2 + (a - b) * d‖
      ≤ ‖a + 2 * b‖ * ‖s‖ ^ 2 + ‖a - b‖ * ‖d‖ := by
        rw [← norm_pow, ← Complex.norm_mul, ← Complex.norm_mul]
        exact norm_add_le _ _
    _ ≤ m * ‖s‖ ^ 2 + m * (‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · exact mul_le_mul (le_max_right _ _) hd (norm_nonneg _) ((norm_nonneg _).trans (le_max_right _ _))
    _ = m * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) * 3 := by
      rw [← mul_add, hnorm]
      ring

theorem symmetricPolynomial_schurAgler_eq (a b : ℂ) :
    schurAglerNorm (quadraticPolynomial (symmetricCoefficients a b)) =
      ENNReal.ofReal (3 * max ‖a + 2 * b‖ ‖a - b‖) := by
  classical
  apply le_antisymm
  · rw [schurAglerNorm_quadraticPolynomial]
    refine sSup_le ?_
    rintro _ ⟨ι, hι, u, hu, rfl⟩
    let m := max ‖a + 2 * b‖ ‖a - b‖
    have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have heq : quadraticPairing (symmetricCoefficients a b) u =
        ∑ k, symmetricQuadratic a b (u 0 k) (u 1 k) (u 2 k) := by
      simp only [quadraticPairing, Finset.mul_sum]

      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset ι))]
      simp only [Fin.sum_univ_three, symmetricCoefficients, symmetricQuadratic]
      apply Finset.sum_congr rfl
      intro k _
      simp only [if_true, eq_self_iff_true,
        if_neg (by decide : (0 : Fin 3) ≠ 1),
        if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 0),
        if_neg (by decide : (1 : Fin 3) ≠ 2), if_neg (by decide : (2 : Fin 3) ≠ 0),
        if_neg (by decide : (2 : Fin 3) ≠ 1)]
      ring
    apply ENNReal.ofReal_le_ofReal
    rw [heq]
    calc
      ‖∑ k, symmetricQuadratic a b (u 0 k) (u 1 k) (u 2 k)‖
        ≤ ∑ k, ‖symmetricQuadratic a b (u 0 k) (u 1 k) (u 2 k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, m * (‖u 0 k‖ ^ 2 + ‖u 1 k‖ ^ 2 + ‖u 2 k‖ ^ 2) :=
        Finset.sum_le_sum fun _ _ => symmetricQuadratic_norm_le _ _ _ _ _
      _ ≤ 3 * m := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        have hsum := add_le_add (add_le_add (hu 0) (hu 1)) (hu 2)
        nlinarith only [mul_le_mul_of_nonneg_left hsum hm]
  · have hmono : Monotone ENNReal.ofReal := fun _ _ => ENNReal.ofReal_le_ofReal
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), hmono.map_max]
    apply max_le
    · have h := quadraticPairing_le_schurAglerNorm (symmetricCoefficients a b)
        (fun (_ : Fin 3) (_ : Fin 1) => 1) (fun _ => by simp)
      convert h using 1
      have hp : quadraticPairing (symmetricCoefficients a b) (fun _ (_ : Fin 1) => 1) =
          3 * (a + 2 * b) := by
        simp [quadraticPairing, symmetricCoefficients, Fin.sum_univ_three]
        ring
      rw [hp, norm_mul]
      norm_num
    · have h := evaluation_le_schurAglerNorm (quadraticPolynomial (symmetricCoefficients a b))
        equilateralTuple
      rw [equilateral_evaluation_norm, equilateralPair_eq, norm_mul] at h
      simpa using h

theorem equilateralPolynomial_schurAgler :
    schurAglerNorm equilateralPolynomial = ENNReal.ofReal (3 * (alpha + 1)) := by
  rw [equilateralPolynomial, symmetricPolynomial_schurAgler_eq]
  have h1 : ‖(alpha : ℂ) + 2 * -1‖ = 2 - alpha := by
    rw [show (alpha : ℂ) + 2 * -1 = ((alpha - 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [alpha_bounds.2])]
    ring
  have h2 : ‖(alpha : ℂ) - -1‖ = alpha + 1 := by
    rw [show (alpha : ℂ) - -1 = ((alpha + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [alpha_bounds.1])]
  rw [h1, h2, max_eq_right (by linarith only [alpha_bounds.1])]

theorem equilateralPolynomial_torusRatio :
    schurAglerNorm equilateralPolynomial / torusNorm equilateralPolynomial = ENNReal.ofReal gamma := by
  rw [equilateralPolynomial_schurAgler, equilateralPolynomial_torusNorm]
  have hpos : 0 < 3 * (alpha + 1) / gamma :=
    div_pos (by linarith only [alpha_bounds.1]) gamma_pos
  rw [← ENNReal.ofReal_div_of_pos hpos]
  congr 1
  field_simp [gamma_pos.ne', show 3 * (alpha + 1) ≠ 0 by linarith only [alpha_bounds.1]]

theorem equilateralPolynomial_polydiskRatio :
    schurAglerNorm equilateralPolynomial / polydiskNorm equilateralPolynomial =
      ENNReal.ofReal gamma := by
  rw [polydiskNorm_eq_torusNorm, equilateralPolynomial_torusRatio]

theorem kaijserVaropoulos_polydiskNorm :
    polydiskNorm (quadraticPolynomial (symmetricCoefficients 1 (-1))) = 5 := by
  rw [polydiskNorm_eq_torusNorm]
  unfold torusNorm
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · rw [eval_symmetricCoefficients, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal
      (symmetricQuadratic_kv_norm_le (z.property 0) (z.property 1) (z.property 2))
  · let z : Torus 3 := ⟨![1, 1, -1], by intro i; fin_cases i <;> simp⟩
    have h := le_iSup (fun z : Torus 3 => ENNReal.ofReal
      ‖MvPolynomial.eval z.val (quadraticPolynomial (symmetricCoefficients 1 (-1)))‖) z
    rw [eval_symmetricCoefficients] at h
    change ENNReal.ofReal ‖symmetricQuadratic 1 (-1) 1 1 (-1)‖ ≤ _ at h
    simpa only [symmetricQuadratic_kv_attains, ENNReal.ofReal_ofNat] using h

end Tridisk
