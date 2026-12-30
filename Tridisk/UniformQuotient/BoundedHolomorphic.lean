import Tridisk.FiniteMoments.HolomorphicCoefficientTests
import Tridisk.Foundations.EvaluationHom
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Bounded holomorphic functions on the polydisk

The underlying functions live on the open polydisk, so values of a chosen
analytic representative outside the domain cannot change equality or the norm.
-/

open Filter Set
open scoped ENNReal Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

private def addRepresentative {d : ℕ} (f g : HolomorphicPolydisk d) : HolomorphicPolydisk d :=
  ⟨fun z ↦ f z + g z, f.analytic.add g.analytic⟩

private def smulRepresentative {d : ℕ} (a : ℂ) (f : HolomorphicPolydisk d) :
    HolomorphicPolydisk d :=
  ⟨fun z ↦ a • f z, analyticOnNhd_const.smul f.analytic⟩

/-- The supremum-norm subspace of bounded functions with analytic representatives. -/
def boundedHolomorphicSubmodule (d : ℕ) :
    Submodule ℂ (BoundedContinuousFunction (OpenPolydisk d) ℂ) where
  carrier := {f | ∃ g : HolomorphicPolydisk d, ∀ z : OpenPolydisk d, f z = g z}
  zero_mem' := ⟨⟨fun _ ↦ 0, analyticOnNhd_const⟩, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨addRepresentative f g, fun z ↦ by
      simp only [BoundedContinuousFunction.add_apply, hf, hg]
      rfl⟩
  smul_mem' := by
    rintro a _ ⟨f, hf⟩
    exact ⟨smulRepresentative a f, fun z ↦ by
      simp only [BoundedContinuousFunction.smul_apply, hf]
      rfl⟩

/-- Scalar `H∞` with its supremum norm. -/
abbrev BoundedHolomorphic (d : ℕ) : Type := ↥(boundedHolomorphicSubmodule d)

variable {d : ℕ}

/-- Choose an analytic representative on the open polydisk. -/
def BoundedHolomorphic.representative (f : BoundedHolomorphic d) : HolomorphicPolydisk d :=
  f.property.choose

theorem BoundedHolomorphic.representative_eq (f : BoundedHolomorphic d) (z : OpenPolydisk d) :
    f.representative z = f.val z :=
  (f.property.choose_spec z).symm

theorem BoundedHolomorphic.scalarNorm_le (f : BoundedHolomorphic d) :
    holomorphicScalarNorm f.representative ≤ ENNReal.ofReal ‖f‖ := by
  refine iSup_le (fun z ↦ ENNReal.ofReal_le_ofReal ?_)
  rw [BoundedHolomorphic.representative_eq]
  exact f.val.norm_coe_le_norm z

/-- The extended scalar norm of the Taylor representative agrees with the
supremum norm of the bounded function. -/
theorem BoundedHolomorphic.scalarNorm_eq (f : BoundedHolomorphic d) :
    holomorphicScalarNorm f.representative = ENNReal.ofReal ‖f‖ := by
  refine le_antisymm f.scalarNorm_le ?_
  have htop := f.scalarNorm_le.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal htop.ne]
  apply ENNReal.ofReal_le_ofReal
  apply (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr
  intro z
  have hb : ENNReal.ofReal ‖f.representative z‖ ≤ holomorphicScalarNorm f.representative :=
    le_iSup (fun w : OpenPolydisk d ↦ ENNReal.ofReal ‖f.representative w‖) z
  rw [f.representative_eq z, ← ENNReal.ofReal_toReal htop.ne] at hb
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb

private theorem taylorBlocks_addRepresentative (f g : HolomorphicPolydisk d) (n : ℕ) :
    taylorBlocks (addRepresentative f g) n = taylorBlocks f n + taylorBlocks g n := by
  unfold taylorBlocks
  rw [powerSeriesBlocks_eq_of_hasFPowerSeriesAt (has_localTaylorSeries (addRepresentative f g))
    ((has_localTaylorSeries f).add (has_localTaylorSeries g)) (Eventually.of_forall (fun _ ↦ rfl))]
  apply MvPolynomial.funext
  intro z
  simp only [eval_powerSeriesBlocks, map_add]
  rfl

private theorem taylorBlocks_smulRepresentative (a : ℂ) (f : HolomorphicPolydisk d) (n : ℕ) :
    taylorBlocks (smulRepresentative a f) n = a • taylorBlocks f n := by
  unfold taylorBlocks
  rw [powerSeriesBlocks_eq_of_hasFPowerSeriesAt (has_localTaylorSeries (smulRepresentative a f))
    ((has_localTaylorSeries f).const_smul (c := a)) (Eventually.of_forall (fun _ ↦ rfl))]
  apply MvPolynomial.funext
  intro z
  rw [eval_powerSeriesBlocks, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
    eval_powerSeriesBlocks]
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem evaluate_add (T : ContractionTuple d E) (p q : Polynomial d) :
    evaluate (p + q) T = evaluate p T + evaluate q T := by
  simp only [← evaluationHom_eq_evaluate, map_add]

private theorem evaluate_smul (T : ContractionTuple d E) (a : ℂ) (p : Polynomial d) :
    evaluate (a • p) T = a • evaluate p T := by
  simp only [← evaluationHom_eq_evaluate, map_smul]

private theorem evaluateHolomorphic_congr {f g : HolomorphicPolydisk d}
    (h : EqOn f g (OpenPolydisk d)) (T : ContractionTuple d E) :
    evaluateHolomorphic f T = evaluateHolomorphic g T := by
  rw [evaluateHolomorphic, evaluateHolomorphic, taylorBlocks_congr h]

variable [CompleteSpace E]

/-- Strict Taylor evaluation on `H∞` as a linear map. -/
def strictEvaluationLinear (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    BoundedHolomorphic d →ₗ[ℂ] Operator E where
  toFun f := evaluateHolomorphic f.representative T
  map_add' f g := by
    have h : EqOn (f + g).representative (addRepresentative f.representative g.representative)
        (OpenPolydisk d) := fun z hz ↦ by
      let w : OpenPolydisk d := ⟨z, hz⟩
      change (f + g).representative w = f.representative w + g.representative w
      rw [BoundedHolomorphic.representative_eq, BoundedHolomorphic.representative_eq,
        BoundedHolomorphic.representative_eq]
      rfl
    rw [evaluateHolomorphic_congr h T, evaluateHolomorphic, evaluateHolomorphic, evaluateHolomorphic]
    simp_rw [taylorBlocks_addRepresentative, evaluate_add]
    exact (evaluateHolomorphic_hasSum f.representative T hT).summable.tsum_add
      (evaluateHolomorphic_hasSum g.representative T hT).summable
  map_smul' a f := by
    have h : EqOn (a • f).representative (smulRepresentative a f.representative)
        (OpenPolydisk d) := fun z hz ↦ by
      let w : OpenPolydisk d := ⟨z, hz⟩
      change (a • f).representative w = a • f.representative w
      rw [BoundedHolomorphic.representative_eq, BoundedHolomorphic.representative_eq]
      rfl
    rw [evaluateHolomorphic_congr h T, evaluateHolomorphic, evaluateHolomorphic]
    simp_rw [taylorBlocks_smulRepresentative, evaluate_smul]
    exact (evaluateHolomorphic_hasSum f.representative T hT).summable.tsum_const_smul a

@[simp] theorem strictEvaluationLinear_apply (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) (f : BoundedHolomorphic d) :
    strictEvaluationLinear T hT f = evaluateHolomorphic f.representative T :=
  rfl

/-- A real uniform bound on the norms of all strict-tuple evaluations. -/
def UniformlyBoundedEvaluation (f : BoundedHolomorphic d) (C : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ContractionTuple d H) (hT : ∀ i, ‖T.operator i‖ < 1), ‖strictEvaluationLinear T hT f‖ ≤ C

/-- Finite Schur–Agler norm is a linear subspace of the bounded holomorphic functions. -/
def finiteSchurAgler (d : ℕ) : Submodule ℂ (BoundedHolomorphic d) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ UniformlyBoundedEvaluation f C}
  zero_mem' := ⟨0, le_rfl, fun _ _ _ _ T hT ↦ by rw [map_zero, norm_zero]⟩
  add_mem' := by
    rintro f g ⟨A, hA, hf⟩ ⟨B, hB, hg⟩
    refine ⟨A + B, add_nonneg hA hB, fun H _ _ _ T hT ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hf H T hT) (hg H T hT))
  smul_mem' := by
    rintro a f ⟨A, hA, hf⟩
    refine ⟨‖a‖ * A, mul_nonneg (norm_nonneg a) hA, fun H _ _ _ T hT ↦ ?_⟩
    rw [map_smul]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hf H T hT) (norm_nonneg _))

theorem mem_finiteSchurAgler_iff (f : BoundedHolomorphic d) :
    f ∈ finiteSchurAgler d ↔ holomorphicSchurAglerNorm f.representative < ⊤ := by
  constructor
  · rintro ⟨C, _, hC⟩
    refine lt_of_le_of_lt ?_ (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
    apply sSup_le
    rintro _ ⟨H, g, h, c, T, hT, rfl⟩
    exact ENNReal.ofReal_le_ofReal (@hC H g h c T hT)
  · intro hf
    let C := (holomorphicSchurAglerNorm f.representative).toReal
    refine ⟨C, ENNReal.toReal_nonneg, fun H _ _ _ T hT ↦ ?_⟩
    have hb := evaluateHolomorphic_le_schurAglerNorm f.representative T hT
    rw [← ENNReal.ofReal_toReal hf.ne] at hb
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb

/-- The scalar-uniform closure of the finite-Schur–Agler-norm subspace. -/
def uniformSAClosure (d : ℕ) : Submodule ℂ (BoundedHolomorphic d) :=
  (finiteSchurAgler d).topologicalClosure

theorem isClosed_uniformSAClosure (d : ℕ) : IsClosed (uniformSAClosure d : Set (BoundedHolomorphic d)) :=
  (finiteSchurAgler d).isClosed_topologicalClosure

instance (d : ℕ) : IsClosed (uniformSAClosure d : Set (BoundedHolomorphic d)) :=
  isClosed_uniformSAClosure d

end
end Tridisk.UniformQuotient

