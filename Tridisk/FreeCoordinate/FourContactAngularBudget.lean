import Tridisk.FreeCoordinate.FourContactAngularBaseline

/-! A coefficient perturbation controls the squared-modulus angular
Hessian uniformly on the torus. The B.1 negative margin dominates the
exact small tilt. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.PinnedDual
open scoped BigOperators ComplexConjugate

noncomputable def coefficientL1 (c : Fin 20 → ℝ) : ℝ := ∑ j, |c j|

noncomputable def angularSize (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, (v j)^2)

theorem angularSize_nonneg (v : Fin 3 → ℝ) : 0 ≤ angularSize v := Real.sqrt_nonneg _

theorem angularSize_sq (v : Fin 3 → ℝ) : angularSize v ^ 2 = ∑ j, (v j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem coord_le_angularSize (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ angularSize v := by
  have hs : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2
  simpa only [sq_abs] using hs

theorem rate_bound (v : Fin 3 → ℝ) (m : Fin 10) : ‖angularRate v m‖ ≤ 2 * angularSize v := by
  rw [angularRate, norm_mul, norm_I, mul_one]
  have hE : ∑ j, exponent m j ≤ 2 := by fin_cases m <;> decide
  calc
    _ ≤ ∑ j, ‖(v j : ℂ) * (exponent m j : ℂ)‖ := norm_sum_le _ _
    _ = ∑ j, |v j| * (exponent m j : ℝ) := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j, angularSize v * (exponent m j : ℝ) := Finset.sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_right (coord_le_angularSize v j) (by positivity))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hs : ∑ j, (exponent m j : ℝ) ≤ 2 := by exact_mod_cast hE
      simpa only [mul_comm (angularSize v) 2] using
        mul_le_mul_of_nonneg_left hs (angularSize_nonneg v)

theorem coefficient_norm_le (c : Fin 20 → ℝ) :
    ∑ m, ‖complexCoefficient c m‖ ≤ coefficientL1 c := by
  unfold coefficientL1
  rw [Fin.sum_univ_add (a := 10) (b := 10), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Complex.norm_le_abs_re_add_abs_im (complexCoefficient c m)

theorem angularJetCurve_norm (c : Fin 20 → ℝ) (p : Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) (n : ℕ) :
    ‖angularJetCurve c p v n 0‖ ≤ coefficientL1 c * (2 * angularSize v) ^ n := by
  simp only [angularJetCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m, ‖complexCoefficient c m‖ * (2 * angularSize v) ^ n := by
      apply Finset.sum_le_sum
      intro m _
      have hunit : ‖pointMonomial p m‖ = 1 := by simp [pointMonomial, hp, norm_mul, norm_pow]
      rw [norm_mul, norm_mul, hunit, mul_one, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (rate_bound v m) n) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (coefficient_norm_le c) (pow_nonneg (mul_nonneg (by norm_num) (angularSize_nonneg v)) n)

private theorem coefficient_sub (a b : Fin 20 → ℝ) (m : Fin 10) :
    complexCoefficient (a - b) m = complexCoefficient a m - complexCoefficient b m := rfl

theorem angularJetCurve_sub (a b : Fin 20 → ℝ) (p : Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (n : ℕ) (t : ℝ) :
    angularJetCurve a p v n t - angularJetCurve b p v n t =
      angularJetCurve (a - b) p v n t := by
  simp [angularJetCurve, coefficient_sub, sub_mul, Finset.sum_sub_distrib]

theorem scaledBase_L1_le : coefficientL1 scaledBaseCoefficient ≤ (181 : ℝ) / 100 := by
  have hscale : 0 ≤ baselineScale ∧ baselineScale ≤ 1 := by norm_num [baselineScale, transferNumerator, transferScale]
  simp only [coefficientL1, scaledBaseCoefficient, abs_mul, abs_of_nonneg hscale.1, ← Finset.mul_sum]
  have hi : ((List.finRange 20).map fun j => |baseCoordinate j|).sum = (1810 : ℤ) := by
    decide +kernel
  rw [finRange_sum] at hi
  have he : (∑ j, |baseCoefficient j|) = (181 : ℝ) / 100 := by
    simp only [baseCoefficient, abs_div, abs_of_nonneg (show (0:ℝ) ≤ 1000 by norm_num),
      ← Finset.sum_div, ← Int.cast_abs, ← Int.cast_sum, hi]
    norm_num
  rw [he]
  nlinarith only [hscale.2]

theorem exactCoefficient_L1_le : coefficientL1 exactCoefficient ≤ 2 := by
  have h := scaledBaseCoefficient_error
  change coefficientL1 (exactCoefficient - scaledBaseCoefficient) < _ at h
  have htri : coefficientL1 exactCoefficient ≤
      coefficientL1 (exactCoefficient - scaledBaseCoefficient) + coefficientL1 scaledBaseCoefficient := by
    unfold coefficientL1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      simpa [Pi.sub_apply, sub_add_cancel] using
        (abs_add_le (exactCoefficient j - scaledBaseCoefficient j) (scaledBaseCoefficient j))
  linarith only [htri, h, scaledBase_L1_le]

end Tridisk.FreeCoordinate.FourContact
