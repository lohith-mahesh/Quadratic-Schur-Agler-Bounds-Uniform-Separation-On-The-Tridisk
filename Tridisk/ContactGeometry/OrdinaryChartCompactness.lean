import Tridisk.ContactGeometry.OrdinaryCoefficientChart
import Tridisk.Foundations.TorusCoefficientBound
import Tridisk.FiniteMoments.PinnedMaximum

/-! # Scalar and pinned norms on the ordinary coefficient chart -/

namespace Tridisk.ContactGeometry

open FiniteMoments MvPolynomial
open scoped ENNReal NNReal ComplexOrder

noncomputable def scalarChartNorm (x : OrdinaryChart) : ℝ := (torusNorm (chartPoly x)).toReal

noncomputable def pinnedChartNorm (x : OrdinaryChart) : ℝ := (pinnedNorm 2 (chartPoly x)).toReal

noncomputable def linearChartNorm (x : OrdinaryChart) : ℝ :=
  scalarChartNorm (degreeMask 1 x)

theorem scalarChartNorm_ge_eval (x : OrdinaryChart) (z : Torus 3) :
    ‖MvPolynomial.eval z.val (chartPoly x)‖ ≤ scalarChartNorm x := by
  have h : ENNReal.ofReal ‖MvPolynomial.eval z.val (chartPoly x)‖ ≤ torusNorm (chartPoly x) :=
    le_iSup (fun z : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval z.val (chartPoly x)‖) z
  simpa [scalarChartNorm] using ENNReal.toReal_mono (torusNorm_lt_top _).ne h

theorem eval_chartPoly_bound (x : OrdinaryChart) (z : Torus 3) :
    ‖MvPolynomial.eval z.val (chartPoly x)‖ ≤ ∑ a, ‖x a‖ := by
  classical
  rw [chartPoly_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hz (i : Fin 3) : ‖z.val i‖ = 1 := z.property i
  simp [eval_monomial, norm_mul, Finsupp.prod_fintype, norm_prod, norm_pow, hz]

theorem chartPinned_moment_expansion {G : Gram 3 2} (hG : IsPinnedGram G) (x : OrdinaryChart) :
    pinnedMomentVector hG (chartPoly x) = ∑ a, x a • pinnedBasis hG a := by
  classical
  rw [pinnedMomentVector, chartPoly_apply]
  change (gramKernel G).mkQ (polynomialVectorLinear 2 (∑ a, monomial (asFinsupp a.val) (x a))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (gramKernel G).mkQ
    (polynomialVector 2 (monomial (Finsupp.equivFunOnFinite.symm a.val) (x a))) = _
  rw [polynomialVector_monomial, pinnedBasis]
  have h : (Pi.single a (x a) : Vectors 3 2) = x a • (Pi.single a 1 : Vectors 3 2) := by
    funext b
    by_cases hb : b = a <;> simp [Pi.single_apply, hb]
  rw [h, map_smul]

theorem pinnedMoment_chartPoly_bound {G : Gram 3 2} (hG : IsPinnedGram G) (x : OrdinaryChart) :
    ‖pinnedMomentVector hG (chartPoly x)‖ ≤ ∑ a, ‖x a‖ := by
  rw [chartPinned_moment_expansion hG]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pinnedBasis_norm_le_one hG a)

private theorem nonnegative_sub_lipschitz (f : OrdinaryChart → ℝ)
    (h : ∀ x y, f x ≤ f y + ∑ a, ‖(x-y) a‖) : Continuous f := by
  apply (show LipschitzWith (Fintype.card OrdinaryCoefficient : ℝ≥0) f from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  have hsum (a : OrdinaryChart) : ∑ j, ‖a j‖ ≤ (Fintype.card OrdinaryCoefficient : ℝ) * ‖a‖ := by
    simpa only [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm a
  have hxy := h x y
  have hyx := h y x
  have hb₁ := hsum (x-y)
  have hb₂ := hsum (y-x)
  rw [norm_sub_rev y x] at hb₂
  rw [abs_le]
  constructor <;> linarith

theorem continuous_scalarChartNorm : Continuous scalarChartNorm := by
  apply nonnegative_sub_lipschitz
  intro x y
  obtain ⟨z,hz⟩ := exists_torus_norming_point (chartPoly x)
  have hx : scalarChartNorm x = ‖MvPolynomial.eval z.val (chartPoly x)‖ := by
    rw [scalarChartNorm, hz, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [hx]
  have h : MvPolynomial.eval z.val (chartPoly x) =
      MvPolynomial.eval z.val (chartPoly y) +
      MvPolynomial.eval z.val (chartPoly (x-y)) := by
    rw [map_sub, map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (scalarChartNorm_ge_eval y z) (eval_chartPoly_bound _ z))

theorem continuous_pinnedChartNorm : Continuous pinnedChartNorm := by
  apply nonnegative_sub_lipschitz
  intro x y
  obtain ⟨G,hG,hx⟩ := pinnedNorm_attains 2 (chartPoly x)
  have hx' : pinnedChartNorm x = ‖pinnedMomentVector hG (chartPoly x)‖ := by
    rw [pinnedChartNorm, hx, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hy : ‖pinnedMomentVector hG (chartPoly y)‖ ≤ pinnedChartNorm y := by
    simpa [pinnedChartNorm] using ENNReal.toReal_mono (pinnedNorm_ne_top 2 (chartPoly y))
      (pinnedMoment_le_pinnedNorm hG (chartPoly y))
  have h : pinnedMomentVector hG (chartPoly x) =
      pinnedMomentVector hG (chartPoly y) +
      pinnedMomentVector hG (chartPoly (x-y)) := by
    change polynomialMomentLinear hG.posSemidef (chartPoly x) = _
    change _ = polynomialMomentLinear hG.posSemidef (chartPoly y) +
      polynomialMomentLinear hG.posSemidef (chartPoly (x-y))
    rw [map_sub, map_sub]
    abel
  rw [hx', h]
  exact (norm_add_le _ _).trans (add_le_add hy (pinnedMoment_chartPoly_bound hG (x-y)))

theorem continuous_linearChartNorm : Continuous linearChartNorm :=
  continuous_scalarChartNorm.comp (continuous_degreeMask 1)

theorem scalarChartNorm_nonneg (x : OrdinaryChart) : 0 ≤ scalarChartNorm x := ENNReal.toReal_nonneg

theorem linearChartNorm_nonneg (x : OrdinaryChart) : 0 ≤ linearChartNorm x :=
  scalarChartNorm_nonneg _

theorem coeff_bound_scalarChartNorm (x : OrdinaryChart) (a : OrdinaryCoefficient) :
    ‖x a‖ ≤ scalarChartNorm x := by
  rw [← coeff_chartPoly x a]
  exact coefficient_norm_le_torusNorm_toReal _ _

theorem scalarUnitOrdinaryChart_compact : IsCompact {x : OrdinaryChart | scalarChartNorm x = 1} := by
  let B : Set OrdinaryChart := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  refine hB.of_isClosed_subset (isClosed_eq continuous_scalarChartNorm continuous_const) ?_
  intro x hx
  refine Set.mem_pi.mpr fun a _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← hx]
  exact coeff_bound_scalarChartNorm x a

theorem linearChartNorm_zero (x : OrdinaryChart) (hx : linearChartNorm x = 0) :
    degreeMask 1 x = 0 := by
  funext a
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact (coeff_bound_scalarChartNorm (degreeMask 1 x) a).trans_eq hx

end Tridisk.ContactGeometry
