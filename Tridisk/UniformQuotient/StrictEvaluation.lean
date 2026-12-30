import Tridisk.UniformQuotient.BoundedHolomorphic

/-! # Strict evaluations are continuous on a smaller polydisk

The same geometric majorant controls any holomorphic function by its bounds
on a fixed compact polydisk, which may be chosen using only the tuple.
-/

open Filter Set
open scoped BigOperators

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem summable_majorant (d : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ d * q ^ k) := by
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ d * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have hs' := (hs.comp_injective Nat.succ_injective).mul_left (1 / q)
  convert hs' using 1
  funext k
  change (k + 1 : ℝ) ^ d * q ^ k =
    (1 / q) * (((k + 1 : ℕ) : ℝ) ^ d * q ^ (k + 1))
  rw [Nat.cast_succ, pow_succ]
  field_simp [hq.ne']
  ring

omit [CompleteSpace E] in
/-- Evaluation at a strict tuple sees only the uniform norm on a smaller polydisk. -/
theorem exists_strictEvaluation_local_bound (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) :
    ∃ s K : ℝ, 0 < s ∧ s < 1 ∧ 0 ≤ K ∧
      ∀ (f : HolomorphicPolydisk d) {C : ℝ}, 0 ≤ C →
        (∀ z : Coordinates d, (∀ i, ‖z i‖ ≤ s) → ‖f z‖ ≤ C) →
        ‖evaluateHolomorphic f T‖ ≤ K * C := by
  obtain ⟨r, hr, hr', hTr⟩ := strict_tuple_radius T hT
  let s := (r + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  let q := r / s
  have hq : 0 < q := div_pos hr hs
  have hq' : q < 1 := (div_lt_one hs).mpr hrs
  let majorant := fun n : ℕ ↦ (n + 1 : ℝ) ^ d * q ^ n
  have hm : Summable majorant := summable_majorant d hq hq'
  let K := ∑' n, majorant n
  refine ⟨s, K, hs, hs', tsum_nonneg (fun n ↦ by dsimp [majorant]; positivity), ?_⟩
  intro f C hC hf
  have hcoeff (n : ℕ) (a : Fin d →₀ ℕ) : ‖(taylorBlocks f n).coeff a‖ ≤ C / s ^ n :=
    coefficient_norm_le_of_torus_bound _ _ (div_nonneg hC (pow_nonneg hs.le n))
      (fun z ↦ taylorBlocks_cauchy_bound_of_bound f hs hs' hf n
        ⟨z.val, torus_subset_closedPolydisk d z.property⟩)
  have hmajor (n : ℕ) : ‖evaluate (taylorBlocks f n) T‖ ≤ majorant n * C := by
    simpa only [majorant, q, mul_left_comm, mul_assoc, mul_comm] using
      homogeneous_evaluation_cauchy_bound (taylorBlocks_homogeneous f n) T hr.le hs hC hTr (hcoeff n)
  calc
    ‖evaluateHolomorphic f T‖ ≤ ∑' n, ‖evaluate (taylorBlocks f n) T‖ :=
      norm_tsum_le_tsum_norm (evaluateHolomorphic_norm_summable f T hT)
    _ ≤ ∑' n, majorant n * C :=
      (evaluateHolomorphic_norm_summable f T hT).tsum_le_tsum hmajor (hm.mul_right C)
    _ = K * C := hm.tsum_mul_right C

/-- Strict evaluation as a continuous linear map for the scalar supremum norm. -/
def strictEvaluation (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    BoundedHolomorphic d →L[ℂ] Operator E :=
  let ex := exists_strictEvaluation_local_bound T hT
  let s := ex.choose
  let K := ex.choose_spec.choose
  let h := ex.choose_spec.choose_spec
  (strictEvaluationLinear T hT).mkContinuous K (fun f ↦
    h.2.2.2 f.representative (norm_nonneg f) (fun z hz ↦ by
      let p : OpenPolydisk d := ⟨z, fun i ↦ (hz i).trans_lt h.2.1⟩
      change ‖f.representative p‖ ≤ ‖f‖
      rw [f.representative_eq p]
      exact f.val.norm_coe_le_norm p))

@[simp] theorem strictEvaluation_apply (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) (f : BoundedHolomorphic d) :
    strictEvaluation T hT f = evaluateHolomorphic f.representative T :=
  rfl

end
end Tridisk.UniformQuotient

