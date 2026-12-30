import Tridisk.UniformQuotient.StrictEvaluation
import Tridisk.Foundations.CoordinateChanges

/-! # Slight enlargement of strict tuples

The Taylor series has a uniform geometric majorant on a sufficiently small
range of rescaling parameters; its evaluation norm changes continuously there.
-/

open Complex Filter Set Metric
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Common scalar multiplication of a commuting tuple, under its precise norm hypothesis. -/
def rescaleTuple (T : ContractionTuple d H) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, a * ‖T.operator i‖ ≤ 1) : ContractionTuple d H where
  operator i := (a : ℂ) • T.operator i
  contractive i := by
    calc
      _ ≤ ‖(a : ℂ)‖ * ‖T.operator i‖ := norm_smul_le _ _
      _ = a * ‖T.operator i‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      _ ≤ 1 := h i
  commutes i j := by
    change ((a : ℂ) • T.operator i) * ((a : ℂ) • T.operator j) =
      ((a : ℂ) • T.operator j) * ((a : ℂ) • T.operator i)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, (T.commutes i j).eq]

private theorem rescale_word (T : ContractionTuple d H) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, a * ‖T.operator i‖ ≤ 1) (word : List (Fin d)) :
    (word.map (rescaleTuple T a ha h).operator).prod =
      (a : ℂ) ^ word.length • (word.map T.operator).prod := by
  induction word with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    change ((a : ℂ) • T.operator i) * ((a : ℂ) ^ w.length • (w.map T.operator).prod) = _
    rw [smul_mul_smul_comm, pow_succ']

theorem rescaleTuple_nilpotent (T : ContractionTuple d H) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, a * ‖T.operator i‖ ≤ 1) {N : ℕ} (hN : JointlyNilpotent T N) :
    JointlyNilpotent (rescaleTuple T a ha h) N := by
  intro w hw
  rw [rescale_word, hN w hw, smul_zero]

private theorem taylorBlocks_rescale (f : HolomorphicPolydisk d) (a : ℂ) (k : ℕ) :
    coordinateScale (fun _ ↦ a) (taylorBlocks f k) = a ^ k • taylorBlocks f k := by
  apply MvPolynomial.funext
  intro z
  rw [eval_coordinateScale, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  change MvPolynomial.eval (a • z) (taylorBlocks f k) = _
  simp only [taylorBlocks, eval_powerSeriesBlocks, ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem norm_taylor_evaluation (T : ContractionTuple d H) (f : BoundedHolomorphic d) (k : ℕ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hs' : s < 1) (hT : ∀ i, ‖T.operator i‖ ≤ r) :
    ‖evaluate (taylorBlocks f.representative k) T‖ ≤
      ((k + 1 : ℝ) ^ d * (r / s) ^ k) * ‖f‖ := by
  have hc (m : Fin d →₀ ℕ) : ‖(taylorBlocks f.representative k).coeff m‖ ≤ ‖f‖ / s ^ k :=
    coefficient_norm_le_of_torus_bound _ _ (by positivity) (fun z ↦ by
      apply taylorBlocks_cauchy_bound_of_bound f.representative hs hs' _ k
        ⟨z.val, torus_subset_closedPolydisk d z.property⟩
      intro w hw
      let v : OpenPolydisk d := ⟨w, fun i ↦ (hw i).trans_lt hs'⟩
      change ‖f.representative v‖ ≤ ‖f‖
      rw [f.representative_eq v]
      exact f.val.norm_coe_le_norm v)
  simpa only [mul_left_comm, mul_assoc, mul_comm] using
    homogeneous_evaluation_cauchy_bound (taylorBlocks_homogeneous f.representative k) T
      hr hs (norm_nonneg f) hT hc

private theorem ext_tuple (A B : ContractionTuple d H) (h : A.operator = B.operator) : A = B := by
  cases A
  cases B
  congr

theorem taylorEval_rescale (T : ContractionTuple d H) (a : ℝ) (ha : 1 < a)
    (h : ∀ i, a * ‖T.operator i‖ ≤ 1) (f : HolomorphicPolydisk d) (k : ℕ) :
    evaluate (taylorBlocks f k) (rescaleTuple T a (zero_le_one.trans ha.le) h) =
      (a : ℂ) ^ k • evaluate (taylorBlocks f k) T := by
  let S := rescaleTuple T a (zero_le_one.trans ha.le) h
  let b := ((a : ℂ)⁻¹)
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hb : ‖b‖ ≤ 1 := by
    dsimp [b]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha₀]
    exact (inv_le_one₀ ha₀).mpr ha.le
  have ba : b * (a : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast ha₀.ne')
  have hab : (a : ℂ) * b = 1 := (mul_comm _ _).trans ba
  have hST : S.scaleCoordinates (fun _ ↦ b) (fun _ ↦ hb) = T := by
    apply ext_tuple
    funext i
    change b • ((a : ℂ) • T.operator i) = T.operator i
    rw [smul_smul, ba, one_smul]
  have he := evaluate_coordinateScale S (fun _ ↦ b) (fun _ ↦ hb) (taylorBlocks f k)
  rw [hST, taylorBlocks_rescale, ← evaluationHom_eq_evaluate, map_smul, evaluationHom_eq_evaluate] at he
  change evaluate (taylorBlocks f k) S = _
  rw [← he, smul_smul, ← mul_pow, hab, one_pow, one_smul]

end
end Tridisk.UniformQuotient
