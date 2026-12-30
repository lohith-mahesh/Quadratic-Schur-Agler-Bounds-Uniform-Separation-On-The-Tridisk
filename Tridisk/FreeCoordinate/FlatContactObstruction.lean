import Tridisk.FreeCoordinate.ChartFreeLift
import Tridisk.FreeCoordinate.FlatWitnessFace
import Tridisk.FreeCoordinate.FlatRatio
import Tridisk.FreeCoordinate.TorusHessianNull

/-! A planar corner separates an extreme point of the exact flat face.
The opposite signs in its second and third columns undo the rephasing
that placed the base contact at the point of all ones. -/

namespace Tridisk.FreeCoordinate

open Complex ContactGeometry FiniteMoments MvPolynomial
open Certificates.PinnedDual Certificates.BernsteinCube FourContact
open scoped ENNReal

noncomputable def signedPlanarWitness : Fin 4 → Fin 2 → ℂ :=
  ![planarWitness 0, -planarWitness 1, -planarWitness 2, planarWitness 3]

theorem signedPlanarWitness_subunit (i : Fin 4) : ∑ j, ‖signedPlanarWitness i j‖ ^ 2 ≤ 1 := by
  fin_cases i
  · simpa [signedPlanarWitness] using planarWitness_subunit (0 : Fin 4)
  · simpa [signedPlanarWitness] using planarWitness_subunit (1 : Fin 4)
  · simpa [signedPlanarWitness] using planarWitness_subunit (2 : Fin 4)
  · simpa [signedPlanarWitness] using planarWitness_subunit (3 : Fin 4)

theorem signedPlanarCorner (c : Fin 10 → ℂ) :
    quadraticPairing (freeLiftMatrix c) signedPlanarWitness =
      c 0 + (c 1 + c 2 - c 7) / 2 + c 4 + c 5 + c 6 -
        (c 8 - c 9) * ((Real.sqrt 3 : ℂ) / 2) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [quadraticPairing, freeLiftMatrix, signedPlanarWitness, planarWitness, Fin.sum_univ_succ]
  linear_combination ((c 4 + c 5 - c 7) / 4) * hs

theorem signedPlanarCorner_re (c : Fin 10 → ℂ) :
    (quadraticPairing (freeLiftMatrix c) signedPlanarWitness).re =
      (c 0).re + ((c 1).re + (c 2).re - (c 7).re) / 2 +
      (c 4).re + (c 5).re + (c 6).re - ((c 8).re - (c 9).re) * (Real.sqrt 3 / 2) := by
  rw [signedPlanarCorner]
  simp only [← Complex.ofReal_ofNat, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_div, mul_zero, sub_zero]

noncomputable def flatPlanarObjective : OrdinaryChart →L[ℝ] ℝ :=
  (show OrdinaryChart →ₗ[ℝ] ℝ from
    { toFun x := (quadraticPairing (chartFreeMatrix x) signedPlanarWitness).re
      map_add' x y := by
        simp [chartFreeMatrix, signedPlanarCorner_re, Complex.add_re]
        ring
      map_smul' t x := by
        simp [chartFreeMatrix, signedPlanarCorner_re, Complex.real_smul, Complex.mul_re]
        ring }).toContinuousLinearMap

theorem flatPlanarObjective_apply (x : OrdinaryChart) :
    flatPlanarObjective x = (quadraticPairing (chartFreeMatrix x) signedPlanarWitness).re := rfl

private noncomputable def flatRawCoefficient (m : Fin 10) : ℝ :=
  ![167,407,407,0,111,111,(flatParameter : ℝ),-225,-180,180] m

private theorem flatNormalizedPolynomial_sum :
    flatNormalizedPolynomial = ∑ m : Fin 10, monomial (asFinsupp (certificateExponent m))
      (((1 / flatNormalizingFactor * flatRawCoefficient m : ℝ) : ℂ)) := by
  have hm (m : Fin 10) :
      (asFinsupp (certificateExponent m)).prod (fun i a => (X i : Polynomial 3) ^ a) =
        ∏ i, (X i : Polynomial 3) ^ certificateExponent m i := by
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : Polynomial 3))]
    simp only [asFinsupp_apply]
  simp only [flatNormalizedPolynomial, monomial_eq, hm]
  simp [flatRawCoefficient, certificateExponent, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Complex.ofReal_mul, map_mul, ← Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring

private theorem flatChartCoefficient (m : Fin 10) :
    flatOrdinaryChart (certificateIndex m) =
      (((1 / flatNormalizingFactor * flatRawCoefficient m : ℝ) : ℂ)) := by
  classical
  let c : Fin 10 → ℂ := fun j => ((1 / flatNormalizingFactor * flatRawCoefficient j : ℝ) : ℂ)
  have hc (j : Fin 10) : polynomialVectorLinear 2
      (monomial (asFinsupp (certificateExponent j)) (c j)) = Pi.single (certificateIndex j) (c j) :=
    polynomialVector_monomial (certificateIndex j) (c j)
  unfold flatOrdinaryChart
  rw [flatNormalizedPolynomial_sum]
  change polynomialVectorLinear 2 (∑ j : Fin 10, monomial (asFinsupp (certificateExponent j)) (c j))
    (certificateIndex m) = c m
  rw [map_sum, Finset.sum_apply]
  simp only [hc, Pi.single_apply]
  rw [Finset.sum_eq_single m]
  · rw [if_pos rfl]
  · intro j _ hj
    exact if_neg (fun h => hj (certificateIndex_injective h.symm))
  · simp

theorem flatPlanarObjective_base_gt :
    (1241 : ℝ) / 1000 < flatPlanarObjective flatOrdinaryChart := by
  let F := flatNormalizingFactor
  let d : ℝ := flatParameter
  have hF : 0 < F := flatNormalizingFactor_pos
  have he : flatPlanarObjective flatOrdinaryChart = (1817 / 2 + d + 180 * Real.sqrt 3) / F := by
    rw [flatPlanarObjective_apply]
    simp only [chartFreeMatrix, signedPlanarCorner_re, flatChartCoefficient, Complex.ofReal_re]
    simp [flatRawCoefficient, ← show F = flatNormalizingFactor from rfl, ← show d = (flatParameter : ℝ) from rfl]
    ring
  rw [he, lt_div_iff₀ hF]
  have hs : (1732 : ℝ) / 1000 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  change (1241 : ℝ) / 1000 * (978 + d) < 1817 / 2 + d + 180 * Real.sqrt 3
  have hd : d < (24237 : ℝ) / 1000 := flatParameter_bounds.2
  linarith only [hs, hd]

theorem flatNullDirection_ne_zero : flatNullDirection ≠ 0 := by
  intro h
  have h₂ := congrFun h 2
  norm_num [flatNullDirection, nullTransverse_last] at h₂

theorem flat_extreme_separation_of_torus_bound
    (hbound : ∀ x y z : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ)) :
    ∃ x ∈ ({y : OrdinaryChart | scalarChartNorm y ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      ‖eval flatContactPoint.val (chartPoly x)‖ = 1 ∧ flatNullDirection ≠ 0 ∧
      (∀ u, torusContactHessian (chartPoly x) flatContactPoint.val flatNullDirection u = 0) ∧
      ENNReal.ofReal gamma * polydiskNorm (chartFreeLift x) < schurAglerNorm (chartFreeLift x) := by
  obtain ⟨x,hx,hface,hmax⟩ := flatWitness_extreme_argmax_of_torus_bound hbound flatPlanarObjective
  have hbase : flatOrdinaryChart ∈ torusFlatFace ordinaryChartExponents
      flatContactPoint flatNullDirection flatOrdinaryChart := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · rw [scalarUnitBall_ordinaryChart]
      obtain ⟨z,hz⟩ := exists_torus_norming_point (chartPoly flatOrdinaryChart)
      rw [Set.mem_setOf_eq, scalarChartNorm, hz, ENNReal.toReal_ofReal (norm_nonneg _),flatChartPoly_eq]
      exact flatNormalized_bound_of_torus_bound hbound z
    · rw [← coefficientMoment_hessian, coefficientPolynomial_ordinaryChart, flatChartPoly_eq]
      exact flatNormalized_hessian_null
  have hvbase : ‖eval flatContactPoint.val (chartPoly flatOrdinaryChart)‖ = 1 := by
    rw [flatChartPoly_eq]
    change ‖eval (fun _ => 1) flatNormalizedPolynomial‖ = 1
    rw [flatNormalized_at_ones, norm_one]
  have hv : eval flatContactPoint.val (chartPoly x) =
      eval flatContactPoint.val (chartPoly flatOrdinaryChart) := by
    simpa only [coefficientMoment_zero, coefficientPolynomial_ordinaryChart] using hface.2.1
  have hcorner := flatPlanarObjective_base_gt.trans_le (hmax _ hbase)
  have hnorm : polydiskNorm (chartFreeLift x) ≤ 1 := by
    rw [chartFreeLift_norm, polydiskNorm_eq_torusNorm]
    exact iSup_le fun z => (ENNReal.ofReal_le_ofReal
      ((scalarChartNorm_ge_eval x z).trans hx.1)).trans_eq ENNReal.ofReal_one
  refine ⟨x,hx,?_,flatNullDirection_ne_zero,?_,?_⟩
  · rw [hv, hvbase]
  · intro u
    rw [← coefficientPolynomial_ordinaryChart]
    apply torusFlatFace_hessian_null ordinaryChartExponents flatContactPoint flatNullDirection _ hface u
    simpa only [coefficientMoment_zero, coefficientPolynomial_ordinaryChart] using hvbase
  · calc
      _ ≤ ENNReal.ofReal gamma * 1 := mul_le_mul_left' hnorm _
      _ < ENNReal.ofReal (1241 / 1000 : ℝ) := by
        rw [mul_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1241 / 1000)]
        linarith only [gamma_bounds.2]
      _ ≤ schurAglerNorm (chartFreeLift x) := by
        have h := quadraticPairing_le_schurAglerNorm (chartFreeMatrix x)
          signedPlanarWitness signedPlanarWitness_subunit
        apply (ENNReal.ofReal_le_ofReal ?_).trans h
        rw [flatPlanarObjective_apply] at hcorner
        exact (hcorner.le.trans (Complex.re_le_norm _))

end Tridisk.FreeCoordinate
