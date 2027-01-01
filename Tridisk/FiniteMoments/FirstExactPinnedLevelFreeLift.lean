import Tridisk.FiniteMoments.FirstExactPinnedLevel
import Tridisk.MixedDegree.HomogeneousLift
import Tridisk.Foundations.QuadraticVariational
import Tridisk.Foundations.Constants
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! The signed four-cycle in the free lift of the first exact level-four
example has the exact operator norm (4+8\sqrt{2}). -/

namespace Tridisk.FiniteMoments

open scoped ENNReal Matrix
open Tridisk.Certificates.PinnedLevelFour

private theorem evalPolynomial (z : Fin 3 → ℂ) :
    MvPolynomial.eval z firstExactPinnedPolynomial =
      1 + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 4 * (z 0 + z 0 * z 1 + z 1 * z 2 - z 2) := by
  classical
  have h (i : Fin 35) : (asFinsupp (exponent i)).prod (fun j e => z j ^ e) =
      ∏ j, z j ^ exponent i j := by
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (z j))]
    simp only [asFinsupp_apply]
  rw [firstExactPinnedPolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial, h]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, exponent, coefficient]
  ring

private noncomputable def firstExactFreeMatrix : Fin 4 → Fin 4 → ℂ :=
  ![![1, 2, 0, -2], ![2, 1, 2, 0], ![0, 2, 1, 2], ![-2, 0, 2, 1]]

private theorem firstExact_freeMatrix_lift :
    homogeneousLift firstExactPinnedPolynomial = quadraticPolynomial firstExactFreeMatrix := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  have h : z.val 0 ≠ 0 := by
    intro h0
    have h1 := z.property 0
    simp [h0] at h1
  rw [eval_homogeneousLift _ firstExactPinnedPolynomial_degree _ h, evalPolynomial,
    eval_quadraticPolynomial]
  simp [firstExactFreeMatrix, Fin.sum_univ_succ]
  field_simp [h]
  ring_nf
  have hInv : z.val 0 ^ 6 * (z.val 0)⁻¹ ^ 6 = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ h,one_pow]
  linear_combination (4*(z.val 1*z.val 2+z.val 2*z.val 3+z.val 0*z.val 1-z.val 0*z.val 3))*hInv

private noncomputable def firstExactUnitColumns : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![(Real.sqrt 2 : ℂ) / 2, (Real.sqrt 2 : ℂ) / 2],
    ![0, 1], ![-(Real.sqrt 2 : ℂ) / 2, (Real.sqrt 2 : ℂ) / 2]]

private theorem firstExactUnitColumns_subunit (i : Fin 4) :
    ∑ j, ‖firstExactUnitColumns i j‖ ^ 2 ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases i <;> norm_num [firstExactUnitColumns, Fin.sum_univ_two, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] <;>
    nlinarith only [hs]

private theorem firstExactFree_lower :
    ENNReal.ofReal (4 + 8 * Real.sqrt 2) ≤ schurAglerNorm
      (quadraticPolynomial firstExactFreeMatrix) := by
  have h := quadraticPairing_le_schurAglerNorm firstExactFreeMatrix firstExactUnitColumns
    firstExactUnitColumns_subunit
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hv : quadraticPairing firstExactFreeMatrix firstExactUnitColumns =
      ((4 + 8 * Real.sqrt 2 : ℝ) : ℂ) := by
    simp [quadraticPairing, firstExactFreeMatrix, firstExactUnitColumns, Fin.sum_univ_succ]
    push_cast
    linear_combination hs
  rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  exact h

private theorem weighted_amgm (x y : ℝ) :
    x * y ≤ Real.sqrt 2 / 2 * x ^ 2 + Real.sqrt 2 / 4 * y ^ 2 := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    simpa [pow_two] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  apply le_of_mul_le_mul_left ?_ hr
  have he : Real.sqrt 2 * (Real.sqrt 2 / 2 * x ^ 2 + Real.sqrt 2 / 4 * y ^ 2) =
      x ^ 2 + y ^ 2 / 2 := by
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * (x ^ 2 / 2 + y ^ 2 / 4) := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  have h : 0 ≤ (Real.sqrt 2 * x - y)^2 := sq_nonneg _
  have hx : (Real.sqrt 2 * x)^2 = 2*x^2 := by
    rw [mul_pow, pow_two (Real.sqrt 2), hs]
  rw [sub_sq, hx] at h
  nlinarith only [h]

private theorem firstExactFree_form (a b c d : ℂ) :
    ‖(a^2 + b^2 + c^2 + d^2) + 4 * (a*(b-d)+c*(b+d))‖ ≤
      (1 + 2 * Real.sqrt 2) * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2) := by
  have hpar := parallelogram_law_with_norm ℂ b d
  simp only [← pow_two] at hpar
  have hp : ‖a*(b-d)+c*(b+d)‖ ≤
      Real.sqrt 2 / 2 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2) := by
    calc
      _ ≤ ‖a*(b-d)‖ + ‖c*(b+d)‖ := norm_add_le _ _
      _ = ‖a‖ * ‖b-d‖ + ‖c‖ * ‖b+d‖ := by rw [norm_mul, norm_mul]
      _ ≤ (Real.sqrt 2 / 2 * ‖a‖^2 + Real.sqrt 2 / 4 * ‖b-d‖^2) +
            (Real.sqrt 2 / 2 * ‖c‖^2 + Real.sqrt 2 / 4 * ‖b+d‖^2) :=
        add_le_add (weighted_amgm _ _) (weighted_amgm _ _)
      _ = _ := by
        have he : Real.sqrt 2 / 4 * (‖b+d‖^2 + ‖b-d‖^2) =
            Real.sqrt 2 / 4 * (2 * (‖b‖^2+‖d‖^2)) := by rw [hpar]
        linarith only [he]
  have hd : ‖a^2 + b^2 + c^2 + d^2‖ ≤ ‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2 := by
    calc
      _ ≤ ‖a^2‖+‖b^2‖+‖c^2‖+‖d^2‖ :=
        (norm_add_le (a^2+b^2+c^2) (d^2)).trans
          (add_le_add_right ((norm_add_le (a^2+b^2) (c^2)).trans
            (add_le_add_right (norm_add_le (a^2) (b^2)) _)) _)
      _ = _ := by simp only [pow_two,norm_mul]
  calc
    _ ≤ ‖a^2 + b^2 + c^2 + d^2‖ + ‖(4:ℂ)*(a*(b-d)+c*(b+d))‖ := norm_add_le _ _
    _ = ‖a^2 + b^2 + c^2 + d^2‖ + 4 * ‖a*(b-d)+c*(b+d)‖ := by rw [norm_mul]; norm_num
    _ ≤ (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2) +
          4 * (Real.sqrt 2 / 2 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2 + ‖d‖^2)) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hp (by norm_num))
    _ = _ := by ring

private theorem firstExactFree_upper :
    schurAglerNorm (quadraticPolynomial firstExactFreeMatrix) ≤
      ENNReal.ofReal (4 + 8 * Real.sqrt 2) := by
  rw [schurAglerNorm_quadraticPolynomial]
  apply sSup_le
  rintro _ ⟨ι, hι, u, hu, rfl⟩
  letI := hι
  apply ENNReal.ofReal_le_ofReal
  have hs : quadraticPairing firstExactFreeMatrix u =
      ∑ k, ((u 0 k ^ 2 + u 1 k ^ 2 + u 2 k ^ 2 + u 3 k ^ 2) +
        4 * (u 0 k * (u 1 k - u 3 k) + u 2 k * (u 1 k + u 3 k))) := by
    unfold quadraticPairing
    simp_rw [Finset.mul_sum]
    have he (i : Fin 4) : (∑ j : Fin 4, ∑ k : ι,
      firstExactFreeMatrix i j * (u i k * u j k)) =
        ∑ k : ι, ∑ j : Fin 4, firstExactFreeMatrix i j * (u i k * u j k) := Finset.sum_comm
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [firstExactFreeMatrix, Fin.sum_univ_succ]
    ring
  have htotal : (∑ k : ι, (‖u 0 k‖^2 + ‖u 1 k‖^2 + ‖u 2 k‖^2 + ‖u 3 k‖^2)) ≤ 4 := by
    simp only [Finset.sum_add_distrib]
    linarith only [hu 0, hu 1, hu 2, hu 3]
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => firstExactFree_form (u 0 k) (u 1 k) (u 2 k) (u 3 k)).trans ?_
  rw [← Finset.mul_sum]
  calc
    _ ≤ (1 + 2 * Real.sqrt 2) * 4 := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by ring

theorem firstExactPinnedPolynomial_free_norm :
    schurAglerNorm (homogeneousLift firstExactPinnedPolynomial) =
      ENNReal.ofReal (4 + 8 * Real.sqrt 2) := by
  rw [firstExact_freeMatrix_lift]
  exact le_antisymm firstExactFree_upper firstExactFree_lower

theorem firstExactPinnedPolynomial_free_exceeds_gamma_of_certificate (cert : ValidCertificate) :
    ENNReal.ofReal gamma * polydiskNorm firstExactPinnedPolynomial <
      schurAglerNorm (homogeneousLift firstExactPinnedPolynomial) := by
  rw [firstExactPinnedPolynomial_free_norm, (firstExactPinnedPolynomial_level_four_exact_of_certificate cert).2.1,
    ← ENNReal.ofReal_mul gamma_pos.le]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  have hs : Real.sqrt (448 / 3 : ℝ) < 123 / 10 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : (141 / 100 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hmul := mul_lt_mul gamma_bounds.2 hs.le (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 448 / 3))
    (by norm_num : (0 : ℝ) ≤ 12314 / 10000)
  linarith only [hmul, h2]

end Tridisk.FiniteMoments
