import Tridisk.UniformQuotient.EvaluationSubstitution
import Tridisk.UniformQuotient.ScalarDiskUpdates
import Tridisk.UniformQuotient.OperatorDiskShift

/-! # Strict substitution for rational disk coordinates -/

open Complex
open scoped Topology

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d : ℕ}

private def denominatorPolynomial (i : Fin d) (α : ℂ) : Polynomial d :=
  1 + MvPolynomial.C α * MvPolynomial.X i

private theorem denominator_bound {α z : ℂ} (_hα : ‖α‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖α‖ ≤ ‖1 + α * z‖ := by
  have h₁ : ‖α * z‖ ≤ ‖α‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz.le
  have h₂ := norm_sub_le (1 + α * z) (α * z)
  rw [add_sub_cancel_right, norm_one] at h₂
  linarith

private def denominatorReciprocal (i : Fin d) (α : ℂ) (hα : ‖α‖ < 1) :
    BoundedHolomorphic d := by
  let f : HolomorphicPolydisk d :=
    ⟨fun z ↦ (1 + α * z i)⁻¹, fun z hz ↦ by
      have ha : AnalyticAt ℂ (fun w : Coordinates d ↦ 1 + α * w i) z :=
        analyticAt_const.add (analyticAt_const.mul
          ((ContinuousLinearMap.proj i : Coordinates d →L[ℂ] ℂ).analyticAt z))
      exact ha.inv (norm_pos_iff.mp <| (sub_pos.mpr hα).trans_le (denominator_bound hα (hz i)))⟩
  let C := (1 - ‖α‖)⁻¹
  have hC (z : OpenPolydisk d) : ‖f z‖ ≤ C := by
    change ‖(1 + α * z.val i)⁻¹‖ ≤ C
    rw [norm_inv]
    have hb := denominator_bound hα (z.property i)
    exact (inv_le_inv₀ ((sub_pos.mpr hα).trans_le hb) (sub_pos.mpr hα)).mpr hb
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨fun z ↦ f z, f.analytic.continuousOn.restrict⟩
    (2 * C) (fun z w ↦ by
      change dist (f z) (f w) ≤ 2 * C
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hC z, hC w])),
    ⟨f, fun _ ↦ rfl⟩⟩

private theorem denominatorReciprocal_apply (i : Fin d) (α : ℂ) (hα : ‖α‖ < 1)
    (z : OpenPolydisk d) : (denominatorReciprocal i α hα).val z = (1 + α * z.val i)⁻¹ :=
  rfl

private theorem denominator_product (i : Fin d) (α : ℂ) (hα : ‖α‖ < 1) :
    holomorphicProduct (boundedPolynomial (denominatorPolynomial i α))
      (denominatorReciprocal i α hα) = boundedPolynomial 1 := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro z
  simp only [holomorphicProduct_apply, denominatorReciprocal_apply, boundedPolynomial_apply,
    denominatorPolynomial, map_add, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact mul_inv_cancel₀ (norm_pos_iff.mp ((sub_pos.mpr hα).trans_le (denominator_bound hα (z.property i))))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem eval_denominator (T : ContractionTuple d H) (hT : ∀ i, ‖T.operator i‖ < 1)
    (i : Fin d) (α : ℂ) : strictEvaluation T hT (boundedPolynomial (denominatorPolynomial i α)) =
      1 + α • T.operator i := by
  rw [strictEvaluation_apply, evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate]
  simp only [denominatorPolynomial, map_add, map_one, map_mul, evaluationHom_X,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_smul]

private theorem strict_eval_reciprocal [Nontrivial H]
    (T : ContractionTuple d H) (hT : ∀ i, ‖T.operator i‖ < 1) (i : Fin d)
    {a : ℝ} (ha : |a| < 1) {η : ℂ} (hη : ‖η‖ = 1) :
    strictEvaluation T hT (denominatorReciprocal i ((a : ℂ) * η)
      (by simpa [norm_mul, hη, Complex.norm_real, Real.norm_eq_abs] using ha)) =
      diskShiftInverse (η • T.operator i) a := by
  let α := (a : ℂ) * η
  have hα : ‖α‖ < 1 := by simpa [α, norm_mul, hη, Complex.norm_real, Real.norm_eq_abs] using ha
  have hS : ‖η • T.operator i‖ < 1 :=
    (norm_smul_le η (T.operator i)).trans_lt (by simpa only [hη, one_mul] using hT i)
  let B := diskShiftInverse (η • T.operator i) a
  have hleft := diskShiftInverse_left (η • T.operator i) hS ha
  let Q := strictEvaluation T hT (denominatorReciprocal i α hα)
  have hright : (1 + (a : ℂ) • (η • T.operator i)) * Q = 1 := by
    have h := congrArg (strictEvaluation T hT) (denominator_product i α hα)
    change strictEvaluation T hT (holomorphicProduct (boundedPolynomial (denominatorPolynomial i α))
      (denominatorReciprocal i α hα)) = strictEvaluation T hT (boundedPolynomial 1) at h
    rw [strictEvaluation_holomorphicProduct, eval_denominator, strictEvaluation_apply T hT (boundedPolynomial 1),
      evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate, map_one] at h
    simpa only [α, Q, smul_smul] using h
  change Q = B
  calc
    Q = (B * (1 + (a : ℂ) • (η • T.operator i))) * Q := by
      rw [show B * (1 + (a : ℂ) • (η • T.operator i)) = 1 from hleft, one_mul]
    _ = B := by rw [mul_assoc, hright, mul_one]

/-- A phase before and after a real disk shift, in one polydisk coordinate. -/
def phasedCoordinateShift {a : ℝ} (ha : |a| < 1)
    {κ η : ℂ} (hκ : ‖κ‖ = 1) (hη : ‖η‖ = 1) (i : Fin d) : PolydiskMap d d :=
  singleCoordinateMap i (fun z ↦ κ * scalarDiskShift a (η * z))
    (fun z hz ↦ by
      rw [norm_mul, hκ, one_mul]
      apply scalarDiskShift_strict ha
      simpa only [norm_mul, hη, one_mul] using hz)
    (fun z hz ↦ by
      have h : ‖η * z‖ < 1 := by simpa only [norm_mul, hη, one_mul] using hz
      exact analyticAt_const.mul ((scalarDiskShift_analyticAt ha h).comp
        (analyticAt_const.mul analyticAt_id)))

private def phasedOperatorTuple [Nontrivial H] {a : ℝ} (ha : |a| < 1)
    {κ η : ℂ} (hκ : ‖κ‖ = 1) (hη : ‖η‖ = 1)
    (i : Fin d) (T : ContractionTuple d H) (hT : ∀ j, ‖T.operator j‖ < 1) :
    ContractionTuple d H := by
  have hA : ‖η • T.operator i‖ < 1 :=
    (norm_smul_le η (T.operator i)).trans_lt (by simpa only [hη, one_mul] using hT i)
  let A := κ • operatorDiskShift (η • T.operator i) a
  have hAc : ‖A‖ < 1 :=
    (norm_smul_le κ (operatorDiskShift (η • T.operator i) a)).trans_lt (by
      rw [hκ, one_mul]
      exact operatorDiskShift_strict (η • T.operator i) hA ha)
  have hcomm (j : Fin d) : Commute (T.operator j) A :=
    (commute_operatorDiskShift _ _ hA ha ((T.commutes j i).smul_right η)).smul_right κ
  refine ⟨fun j ↦ if j = i then A else T.operator j, ?_, ?_⟩
  · intro j
    change ‖if j = i then A else T.operator j‖ ≤ 1
    split_ifs
    · exact hAc.le
    · exact T.contractive j
  · intro j k
    change Commute (if j = i then A else T.operator j) (if k = i then A else T.operator k)
    split_ifs
    · exact Commute.refl _
    · exact (hcomm k).symm
    · exact hcomm j
    · exact T.commutes _ _

theorem phasedOperatorTuple_strict [Nontrivial H] {a : ℝ} (ha : |a| < 1)
    {κ η : ℂ} (hκ : ‖κ‖ = 1) (hη : ‖η‖ = 1)
    (i : Fin d) (T : ContractionTuple d H) (hT : ∀ j, ‖T.operator j‖ < 1) :
    ∀ j, ‖(phasedOperatorTuple ha hκ hη i T hT).operator j‖ < 1 := by
  intro j
  change ‖if j = i then κ • operatorDiskShift (η • T.operator i) a else T.operator j‖ < 1
  split_ifs
  · refine (norm_smul_le κ (operatorDiskShift (η • T.operator i) a)).trans_lt ?_
    rw [hκ, one_mul]
    apply operatorDiskShift_strict _ _ ha
    exact (norm_smul_le η (T.operator i)).trans_lt (by simpa only [hη, one_mul] using hT i)
  · exact hT j

private def numeratorPolynomial (i : Fin d) (a : ℝ) (κ η : ℂ) : Polynomial d :=
  MvPolynomial.C κ * (MvPolynomial.C (a : ℂ) + MvPolynomial.C η * MvPolynomial.X i)

private theorem eval_numerator (T : ContractionTuple d H) (hT : ∀ i, ‖T.operator i‖ < 1)
    (i : Fin d) (a : ℝ) (κ η : ℂ) :
    strictEvaluation T hT (boundedPolynomial (numeratorPolynomial i a κ η)) =
      κ • ((a : ℂ) • (1 : Operator H) + η • T.operator i) := by
  rw [strictEvaluation_apply, evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate]
  simp only [numeratorPolynomial, map_mul, map_add, map_one, evaluationHom_X,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul]

private theorem shifted_coordinate_evaluates [Nontrivial H] {a : ℝ} (ha : |a| < 1)
    {κ η : ℂ} (hκ : ‖κ‖ = 1) (hη : ‖η‖ = 1)
    (i : Fin d) (T : ContractionTuple d H) (hT : ∀ j, ‖T.operator j‖ < 1) (j : Fin d) :
    strictEvaluation T hT ((phasedCoordinateShift ha hκ hη i).pullback (boundedPolynomial (MvPolynomial.X j))) =
      (phasedOperatorTuple ha hκ hη i T hT).operator j := by
  by_cases h : j = i
  · subst j
    have hα : ‖(a : ℂ) * η‖ < 1 := by simpa [norm_mul, hη, Complex.norm_real, Real.norm_eq_abs] using ha
    let R := denominatorReciprocal i ((a : ℂ) * η) hα
    have he :
        (phasedCoordinateShift ha hκ hη i).pullback (boundedPolynomial (MvPolynomial.X i)) =
          holomorphicProduct (boundedPolynomial (numeratorPolynomial i a κ η)) R := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro z
      simp only [PolydiskMap.pullback_apply, phasedCoordinateShift, PolydiskMap.mapOpen,
        singleCoordinateMap, boundedPolynomial_apply, MvPolynomial.eval_X, if_pos rfl, if_true, holomorphicProduct_apply,
        numeratorPolynomial, map_mul, map_add, MvPolynomial.eval_C, R, denominatorReciprocal_apply,
        scalarDiskShift_formula, div_eq_mul_inv, mul_assoc]
    rw [he, strictEvaluation_holomorphicProduct, eval_numerator, strict_eval_reciprocal T hT i ha hη]
    simp only [phasedOperatorTuple, if_pos rfl, if_true, operatorDiskShift, smul_mul_assoc]
  · have he : (phasedCoordinateShift ha hκ hη i).pullback (boundedPolynomial (MvPolynomial.X j)) =
      boundedPolynomial (MvPolynomial.X j) := by
      apply Subtype.ext
      exact BoundedContinuousFunction.ext (fun z ↦ by
        simp [PolydiskMap.pullback_apply, phasedCoordinateShift, PolydiskMap.mapOpen, singleCoordinateMap, h])
    rw [he, strictEvaluation_apply, evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate, evaluationHom_X]
    simp only [phasedOperatorTuple, if_neg h]

/-- Substituting a phased disk automorphism in any one coordinate of a strict tuple
preserves strictness and represents the scalar pullback under Taylor evaluation. -/
theorem phasedCoordinateShift_substitution {a : ℝ} (ha : |a| < 1)
    {κ η : ℂ} (hκ : ‖κ‖ = 1) (hη : ‖η‖ = 1)
    (i : Fin d) (T : ContractionTuple d H) (hT : ∀ j, ‖T.operator j‖ < 1) :
    ∃ (S : ContractionTuple d H) (hS : ∀ j, ‖S.operator j‖ < 1), ∀ f,
      strictEvaluation T hT ((phasedCoordinateShift ha hκ hη i).pullback f) =
        strictEvaluation S hS f := by
  by_cases hh : Nontrivial H
  · letI := hh
    let S := phasedOperatorTuple ha hκ hη i T hT
    let hS := phasedOperatorTuple_strict ha hκ hη i T hT
    exact ⟨S, hS, fun f ↦ strictEvaluation_pullback _ T S hT hS
      (shifted_coordinate_evaluates ha hκ hη i T hT) f⟩
  · letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp hh
    exact ⟨T, hT, fun _ ↦ Subsingleton.elim _ _⟩

end Tridisk.UniformQuotient
