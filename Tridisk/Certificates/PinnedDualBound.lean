import Tridisk.Certificates.PinnedDualGram
import Tridisk.Certificates.PinnedDualTrace
import Tridisk.FiniteMoments.PinnedMaximum

/-! The certified Appendix B.4 bound for the actual pinned tests, with
the extra residual margin yielding a strict inequality. -/

namespace Tridisk.Certificates.PinnedDual

open Matrix Tridisk Tridisk.FiniteMoments
open scoped BigOperators Matrix ENNReal

noncomputable section

local instance : DecidableEq (DegreeBall 3 2) := Classical.decEq _

noncomputable def pinnedBasePolynomial (flat : Bool) : Polynomial 3 :=
  ∑ i : Fin 10, MvPolynomial.monomial (asFinsupp (certificateExponent i))
    (certificateCoefficient flat i : ℂ)

theorem baseCoefficients_table (flat : Bool) : ∀ i : Fin 10,
    baseCoefficientNumerator flat i =
      ![167 * parameterDenominator flat, -407 * parameterDenominator flat,
        -407 * parameterDenominator flat, 0, 111 * parameterDenominator flat,
        111 * parameterDenominator flat, parameterNumerator flat,
        -225 * parameterDenominator flat, 180 * parameterDenominator flat,
        -180 * parameterDenominator flat] i := by
  cases flat <;> decide +kernel

theorem pinnedBasePolynomial_eval (flat : Bool) (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (pinnedBasePolynomial flat) =
      (167 - 407*z 0 - 407*z 1 + 111*(z 0)^2 + 111*(z 1)^2 +
        ((parameterNumerator flat : ℂ) / (parameterDenominator flat : ℂ))*(z 2)^2 -
        225*z 0*z 1 + 180*z 0*z 2 - 180*z 1*z 2) / 1000 := by
  classical
  have h (i : Fin 10) :
      (asFinsupp (certificateExponent i)).prod (fun j e => z j ^ e) =
        ∏ j, z j ^ certificateExponent i j := by
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (z j))]
    simp only [asFinsupp_apply]
  simp only [pinnedBasePolynomial, map_sum, MvPolynomial.eval_monomial, h,
    certificateCoefficient, baseCoefficients_table]
  simp [certificateExponent, Fin.sum_univ_succ, Fin.prod_univ_succ]
  cases flat <;> norm_num [parameterNumerator, parameterDenominator] <;> ring

theorem pinnedBasePolynomial_vector (flat : Bool) :
    polynomialVector 2 (pinnedBasePolynomial flat) =
      ∑ i : Fin 10, Pi.single (certificateIndex i) (certificateCoefficient flat i : ℂ) := by
  classical
  funext a
  simp only [polynomialVector_apply, pinnedBasePolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_apply, Pi.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hiff : asFinsupp (certificateExponent i) = Finsupp.equivFunOnFinite.symm a.val ↔
      a = certificateIndex i := by
    constructor
    · intro h
      exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h).symm
    · rintro rfl
      rfl
  by_cases h : a = certificateIndex i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem pinnedBasePolynomial_moment {G : Gram 3 2} (hG : IsPinnedGram G) (flat : Bool) :
    pinnedMomentVector hG (pinnedBasePolynomial flat) =
      ∑ i : Fin 10, (certificateCoefficient flat i : ℂ) • pinnedBasis hG (certificateIndex i) := by
  classical
  unfold pinnedMomentVector
  rw [pinnedBasePolynomial_vector, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsingle : (Pi.single (certificateIndex i) (certificateCoefficient flat i : ℂ) : Vectors 3 2) =
      (certificateCoefficient flat i : ℂ) • (Pi.single (certificateIndex i) (1 : ℂ) : Vectors 3 2) := by
    ext j
    by_cases hj : j = certificateIndex i <;> simp [Pi.single_apply, hj, Pi.smul_apply, smul_eq_mul]
  rw [pinnedBasis, hsingle, map_smul]

theorem pinnedBasePolynomial_sq_bound {G : Gram 3 2} (hG : IsPinnedGram G) (flat : Bool) :
    ‖pinnedMomentVector hG (pinnedBasePolynomial flat)‖ ^ 2 ≤ certificateBound := by
  classical
  have hR : (certificateResidual flat).PosSemidef := certificateResidual_psd flat
  have hC := certificate_upper (realFamilyGram_psd _) (pinnedRealGram_unit hG)
    (certificateCoefficient flat) certificateBound (placement ℝ initialIndex)
    (fun k => placement ℝ (shiftedIndex k)) (certificateDual flat)
    (certificateDual_psd flat) (pinnedRealGram_defect hG) hR
  have hM : certificateCoefficient flat ⬝ᵥ (pinnedRealGram hG *ᵥ certificateCoefficient flat) =
      ‖pinnedMomentVector hG (pinnedBasePolynomial flat)‖ ^ 2 := by
    rw [pinnedBasePolynomial_moment hG]
    simpa only [pinnedRealGram, star_trivial] using
      (realFamilyGram_form (fun i => pinnedBasis hG (certificateIndex i)) (certificateCoefficient flat))
  exact hM ▸ hC

theorem pinnedBasePolynomial_norm_lt (flat : Bool) :
    pinnedNorm 2 (pinnedBasePolynomial flat) < ENNReal.ofReal (111 / 100) := by
  obtain ⟨G, hG, hEq⟩ := pinnedNorm_attains 2 (pinnedBasePolynomial flat)
  rw [hEq, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 111 / 100)]
  have h := pinnedBasePolynomial_sq_bound hG flat
  have hmargin : certificateBound < (111 / 100 : ℝ) ^ 2 := by norm_num [certificateBound]
  nlinarith [(norm_nonneg (pinnedMomentVector hG (pinnedBasePolynomial flat)))]

theorem fourContactBase_pinnedNorm :
    pinnedNorm 2 (pinnedBasePolynomial false) < ENNReal.ofReal (111 / 100) :=
  pinnedBasePolynomial_norm_lt false

theorem flatContactBase_pinnedNorm :
    pinnedNorm 2 (pinnedBasePolynomial true) < ENNReal.ofReal (111 / 100) :=
  pinnedBasePolynomial_norm_lt true

end

end Tridisk.Certificates.PinnedDual

