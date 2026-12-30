import Tridisk.FreeCoordinate.FourContactCoefficientTransfer
import Tridisk.Certificates.PinnedDualBound
import Tridisk.FiniteMoments.CoefficientMoments

/-! The strict base pinned certificate remains valid for the exact
four-contact perturbation, with a separately checked coefficient margin. -/

namespace Tridisk.FreeCoordinate.FourContact

open Tridisk.Certificates.PinnedDual Tridisk.FiniteMoments Complex
open scoped BigOperators ENNReal

noncomputable def exactPinnedPolynomial : Polynomial 3 :=
  ∑ m : Fin 10, MvPolynomial.monomial (asFinsupp (certificateExponent m))
    (complexCoefficient exactCoefficient m)

theorem exactPinnedPolynomial_eval (z : Fin 3 → ℂ) :
    MvPolynomial.eval z exactPinnedPolynomial = evalQuadratic exactCoefficient z := by
  classical
  have hm (i : Fin 10) : (asFinsupp (certificateExponent i)).prod (fun j e => z j ^ e) =
      ∏ j, z j ^ certificateExponent i j := by
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (z j))]
    simp only [asFinsupp_apply]
  simp only [exactPinnedPolynomial, map_sum, MvPolynomial.eval_monomial, hm, evalQuadratic]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he (j : Fin 3) : certificateExponent m j = exponent m j := by
    fin_cases m <;> fin_cases j <;> decide
  simp [pointMonomial, he, Fin.prod_univ_succ, mul_assoc]

theorem pinnedMoment_exact {G : Gram 3 2} (hG : IsPinnedGram G) :
    pinnedMomentVector hG exactPinnedPolynomial =
      ∑ m : Fin 10, complexCoefficient exactCoefficient m • pinnedBasis hG (certificateIndex m) := by
  classical
  have hv : polynomialVector 2 exactPinnedPolynomial =
      ∑ m : Fin 10, Pi.single (certificateIndex m) (complexCoefficient exactCoefficient m) := by
    change polynomialVectorLinear 2 exactPinnedPolynomial = _
    rw [exactPinnedPolynomial, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact polynomialVector_monomial (certificateIndex m) _
  unfold pinnedMomentVector
  rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hs : (Pi.single (certificateIndex m) (complexCoefficient exactCoefficient m) : Vectors 3 2) =
      complexCoefficient exactCoefficient m • (Pi.single (certificateIndex m) (1 : ℂ) : Vectors 3 2) := by
    classical
    ext j
    by_cases hj : j = certificateIndex m <;> simp [Pi.single_apply, hj, Pi.smul_apply, smul_eq_mul]
  rw [pinnedBasis, hs, map_smul]

theorem scaledBase_complex_value (m : Fin 10) :
    complexCoefficient scaledBaseCoefficient m =
      (baselineScale : ℂ) * (certificateCoefficient false m : ℂ) := by
  have hre : baseCoefficient (Fin.castAdd 10 m) = certificateCoefficient false m := by
    fin_cases m <;> norm_num [baseCoefficient, baseCoordinate, certificateCoefficient,
      baseCoefficients_table, parameterDenominator, parameterNumerator, monomialOfColumn,
      Fin.castAdd, Fin.addNat]
  have him : baseCoefficient (Fin.natAdd 10 m) = 0 := by
    simp [baseCoefficient, baseCoordinate, col_right]
  apply Complex.ext
  · simp [complexCoefficient, scaledBaseCoefficient, hre, Complex.mul_re]
  · change baselineScale * baseCoefficient (Fin.natAdd 10 m) =
      ((baselineScale : ℂ) * (certificateCoefficient false m : ℂ)).im
    rw [him, mul_zero]
    simp [Complex.mul_im]

theorem exact_pinned_lt : pinnedNorm 2 exactPinnedPolynomial < ENNReal.ofReal (111 / 100 : ℝ) := by
  obtain ⟨G, hG, hp⟩ := pinnedNorm_attains 2 exactPinnedPolynomial
  rw [hp, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 111 / 100)]
  let B := pinnedMomentVector hG (pinnedBasePolynomial false)
  let Q := pinnedMomentVector hG exactPinnedPolynomial
  have hb : ‖B‖ < (111 / 100 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 111 / 100)).mp
      ((pinnedMoment_le_pinnedNorm hG (pinnedBasePolynomial false)).trans_lt
        fourContactBase_pinnedNorm)
  have hd : Q - (baselineScale : ℂ) • B =
      ∑ m : Fin 10, (complexCoefficient exactCoefficient m - complexCoefficient scaledBaseCoefficient m)
        • pinnedBasis hG (certificateIndex m) := by
    dsimp only [B, Q]
    rw [pinnedMoment_exact hG, pinnedBasePolynomial_moment hG, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      rw [sub_smul, scaledBase_complex_value, mul_smul]
  have he : ‖Q - (baselineScale : ℂ) • B‖ < (1 : ℝ) / 10 ^ 15 := by
    rw [hd]
    apply (norm_sum_le _ _).trans_lt
    apply lt_of_le_of_lt _ scaledBaseCoefficient_error
    rw [Fin.sum_univ_add (a := 10) (b := 10), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [norm_smul]
    have hh := mul_le_of_le_one_right (norm_nonneg (complexCoefficient exactCoefficient m -
      complexCoefficient scaledBaseCoefficient m)) (pinnedBasis_norm_le_one hG (certificateIndex m))
    exact hh.trans (by simpa [complexCoefficient] using
      Complex.norm_le_abs_re_add_abs_im (complexCoefficient exactCoefficient m -
        complexCoefficient scaledBaseCoefficient m))
  have hscale : (0 : ℝ) < baselineScale := by norm_num [baselineScale, transferNumerator, transferScale]
  have h := norm_add_le (Q - (baselineScale : ℂ) • B) ((baselineScale : ℂ) • B)
  rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale] at h
  change ‖Q‖ < _
  have hmul := mul_lt_mul_of_pos_left hb hscale
  have hmargin : baselineScale * (111 / 100 : ℝ) + 1 / 10 ^ 15 < 111 / 100 := by
    norm_num [baselineScale, transferNumerator, transferScale]
  linarith only [h, hmul, he, hmargin]

end Tridisk.FreeCoordinate.FourContact
