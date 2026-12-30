import Tridisk.UniformQuotient.TupleTaylorRescale
import Tridisk.UniformQuotient.EvaluationSubstitution

/-! # Scalar dilation and Taylor evaluation commute -/

open Complex

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d : ℕ}

/-- Multiplying every coordinate by a strictly positive subunit factor. -/
def radialPolydiskMap (r : ℝ) (hr : 0 < r) (hr' : r < 1) : PolydiskMap d d where
  toFun z := (r : ℂ) • z
  analytic z _ :=
    (analyticAt_id : AnalyticAt ℂ (id : Coordinates d → Coordinates d) z).const_smul (c := (r : ℂ))
  mapsTo z hz j := by
    change ‖(r : ℂ) * z j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (hz j).le).trans_lt hr'

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation on the original tuple equals evaluation of the dilated scalar
function on the enlarged tuple. -/
theorem strictEvaluation_rescale_consistent
    (T : ContractionTuple d H) (hT : ∀ j, ‖T.operator j‖ < 1)
    (a : ℝ) (ha : 1 < a) (h : ∀ j, a * ‖T.operator j‖ ≤ 1)
    (hS : ∀ j, ‖(rescaleTuple T a (zero_le_one.trans ha.le) h).operator j‖ < 1)
    (f : BoundedHolomorphic d) :
    strictEvaluation (rescaleTuple T a (zero_le_one.trans ha.le) h) hS
      ((radialPolydiskMap a⁻¹ (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha)).pullback f) =
      strictEvaluation T hT f := by
  let r := a⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans ha)
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ ha
  let u : PolydiskMap d d := radialPolydiskMap r hr hr'
  let S := rescaleTuple T a (zero_le_one.trans ha.le) h
  change strictEvaluation S hS (u.pullback f) = strictEvaluation T hT f
  refine strictEvaluation_pullback u S T hS hT ?_ f
  intro j
  have hu : u.pullback (boundedPolynomial (MvPolynomial.X j)) =
      boundedPolynomial (MvPolynomial.C (r : ℂ) * MvPolynomial.X j) := by
    apply Subtype.ext
    exact BoundedContinuousFunction.ext (fun z ↦ by
      simp only [PolydiskMap.pullback_apply, boundedPolynomial_apply, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      rfl)
  rw [hu, strictEvaluation_apply, evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate,
    map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, evaluationHom_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change (r : ℂ) • ((a : ℂ) • T.operator j) = _
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (zero_lt_one.trans ha).ne',
    Complex.ofReal_one, one_smul]

end Tridisk.UniformQuotient

