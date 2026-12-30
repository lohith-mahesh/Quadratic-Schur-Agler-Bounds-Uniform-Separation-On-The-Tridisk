import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.Compact

/-! # Contractive quotient retractions

The quotient step of uniform separation uses norm-decreasing encoding and recovery.
The identities are required only after passing to the two quotients.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Tridisk.UniformQuotient

section Retraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (U : Submodule ℂ E) (V : Submodule ℂ F)

private def mapQuotient (f : E →L[ℂ] F) (h : ∀ x ∈ U, f x ∈ V) :
    E ⧸ U →ₗ[ℂ] F ⧸ V :=
  U.mapQ V f.toLinearMap h

@[simp] private theorem mapQuotient_mk (f : E →L[ℂ] F) (h : ∀ x ∈ U, f x ∈ V) (x : E) :
    mapQuotient U V f h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  rfl

private theorem mapQuotient_norm_le (f : E →L[ℂ] F) (h : ∀ x ∈ U, f x ∈ V)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (x : E ⧸ U) :
    ‖mapQuotient U V f h x‖ ≤ ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt x hε
  rw [mapQuotient_mk]
  exact ((Submodule.Quotient.norm_mk_le V (f y)).trans (hf y)).trans hy.le

variable (e : E →L[ℂ] F) (r : F →L[ℂ] E)
  (he : ∀ x, ‖e x‖ ≤ ‖x‖) (hr : ∀ y, ‖r y‖ ≤ ‖y‖)
  (heU : ∀ x ∈ U, e x ∈ V) (hrV : ∀ y ∈ V, r y ∈ U)
  (hre : ∀ x, r (e x) - x ∈ U)

include hre in
private theorem recovery (x : E ⧸ U) :
    mapQuotient V U r hrV (mapQuotient U V e heU x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U x
  simpa only [mapQuotient_mk] using
    ((Submodule.Quotient.eq U).mpr (hre y) :
      (Submodule.Quotient.mk (r (e y)) : E ⧸ U) = Submodule.Quotient.mk y)

include hre in
/-- The encoding is isometric on the quotient, even if it is not isometric before quotienting. -/
def quotientIsometry : (E ⧸ U) →ₗᵢ[ℂ] (F ⧸ V) where
  toLinearMap := mapQuotient U V e heU
  norm_map' x := le_antisymm (mapQuotient_norm_le U V e heU he x) <| by
    calc
      _ = ‖mapQuotient V U r hrV (mapQuotient U V e heU x)‖ :=
        congrArg norm (recovery U V e r heU hrV hre x).symm
      _ ≤ _ := mapQuotient_norm_le V U r hrV hr _

/-- Projection onto the encoded quotient. Its norm is at most one. -/
def quotientProjection : (F ⧸ V) →L[ℂ] (F ⧸ V) :=
  ((mapQuotient U V e heU).comp (mapQuotient V U r hrV)).mkContinuous 1 <| by
    intro x
    simpa only [one_mul] using
      (mapQuotient_norm_le U V e heU he _).trans (mapQuotient_norm_le V U r hrV hr x)

private theorem projection_norm_le (x : F ⧸ V) :
    ‖quotientProjection U V e r he hr heU hrV x‖ ≤ ‖x‖ :=
  (mapQuotient_norm_le U V e heU he _).trans (mapQuotient_norm_le V U r hrV hr x)

theorem quotientProjection_fixes (x : E ⧸ U) :
    quotientProjection U V e r he hr heU hrV (quotientIsometry U V e r he hr heU hrV hre x) =
    quotientIsometry U V e r he hr heU hrV hre x := by
  change mapQuotient U V e heU
    (mapQuotient V U r hrV (mapQuotient U V e heU x)) = mapQuotient U V e heU x
  rw [recovery U V e r heU hrV hre]

theorem quotientProjection_range :
    Set.range (quotientProjection U V e r he hr heU hrV) =
      Set.range (quotientIsometry U V e r he hr heU hrV hre) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mapQuotient V U r hrV x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, quotientProjection_fixes U V e r he hr heU hrV hre x⟩

include hre in
theorem quotientProjection_idempotent (x : F ⧸ V) :
    quotientProjection U V e r he hr heU hrV (quotientProjection U V e r he hr heU hrV x) =
      quotientProjection U V e r he hr heU hrV x :=
  quotientProjection_fixes U V e r he hr heU hrV hre (mapQuotient V U r hrV x)

include hre in
theorem quotientProjection_norm_one {x : E ⧸ U} (hx : ‖x‖ = 1) :
    ‖quotientProjection U V e r he hr heU hrV‖ = 1 := by
  let i := quotientIsometry U V e r he hr heU hrV hre
  let p := quotientProjection U V e r he hr heU hrV
  have hi : ‖i x‖ = 1 := (i.norm_map x).trans hx
  have hp : p (i x) = i x := quotientProjection_fixes U V e r he hr heU hrV hre x
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound p zero_le_one ?_) ?_
  · intro y
    simpa only [one_mul] using projection_norm_le U V e r he hr heU hrV y
  · simpa only [hp, hi, mul_one] using p.le_opNorm (i x)

include r he hr heU hrV hre in
/-- The norm-one lift is attained if the input is a norm-one lift on the sequence side. -/
theorem quotientProjection_attained {x : E} (hx : ‖x‖ = 1)
    (hxU : ‖(Submodule.Quotient.mk x : E ⧸ U)‖ = 1) :
    ‖e x‖ = 1 ∧ Metric.infDist (e x) (V : Set F) = 1 := by
  have hi := (quotientIsometry U V e r he hr heU hrV hre).norm_map (Submodule.Quotient.mk x)
  change ‖(Submodule.Quotient.mk (e x) : F ⧸ V)‖ =
    ‖(Submodule.Quotient.mk x : E ⧸ U)‖ at hi
  rw [hxU] at hi
  refine ⟨le_antisymm ((he x).trans_eq hx) (by simpa only [hi] using Submodule.Quotient.norm_mk_le V (e x)), ?_⟩
  exact (QuotientAddGroup.norm_mk (S := V.toAddSubgroup) (e x)).symm.trans hi

end Retraction

/-- The normed space of bounded complex sequences with the supremum norm. -/
abbrev BoundedSequences := BoundedContinuousFunction ℕ ℂ

/-- The canonical closed subspace of sequences tending to zero. -/
def nullSequences : Submodule ℂ BoundedSequences where
  carrier := {a | Tendsto a atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := fun {a b} ha hb ↦ by
    simpa only [zero_add] using
      (show Tendsto (fun n ↦ a n) atTop (𝓝 0) from ha).add
        (show Tendsto (fun n ↦ b n) atTop (𝓝 0) from hb)
  smul_mem' := fun c {a} ha ↦ by
    simpa only [smul_zero] using (show Tendsto (fun n ↦ a n) atTop (𝓝 0) from ha).const_smul c

@[simp] theorem mem_nullSequences (a : BoundedSequences) :
    a ∈ nullSequences ↔ Tendsto a atTop (𝓝 0) :=
  Iff.rfl

theorem isClosed_nullSequences : IsClosed (nullSequences : Set BoundedSequences) := by
  have he : (nullSequences : Set BoundedSequences) =
      Set.range (ZeroAtInftyContinuousMap.toBCF : ZeroAtInftyContinuousMap ℕ ℂ → BoundedSequences) := by
    ext a
    constructor
    · intro ha
      have ht := (mem_nullSequences a).mp ha
      rw [← cocompact_eq_atTop] at ht
      exact ⟨⟨a.toContinuousMap, ht⟩, BoundedContinuousFunction.ext (fun _ ↦ rfl)⟩
    · rintro ⟨f, rfl⟩
      apply (mem_nullSequences _).mpr
      rw [← cocompact_eq_atTop]
      exact zero_at_infty f
  rw [he]
  exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

instance : IsClosed (nullSequences : Set BoundedSequences) := isClosed_nullSequences

/-- The constant one sequence attains norm one in the quotient by null sequences. -/
theorem norm_mk_one_nullSequences :
    ‖(Submodule.Quotient.mk (1 : BoundedSequences) : BoundedSequences ⧸ nullSequences)‖ = 1 := by
  refine le_antisymm (by simpa only [norm_one] using
    Submodule.Quotient.norm_mk_le nullSequences (1 : BoundedSequences)) ?_
  let q : BoundedSequences ⧸ nullSequences := Submodule.Quotient.mk 1
  change 1 ≤ ‖q‖
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, hnorm⟩ := Submodule.Quotient.norm_mk_lt q hε
  have hnull : a - 1 ∈ nullSequences := (Submodule.Quotient.eq nullSequences).mp ha
  have ht : Tendsto a atTop (𝓝 (1 : ℂ)) := by
    simpa using ((mem_nullSequences _).mp hnull).add_const (1 : ℂ)
  have h₁ : (1 : ℝ) ≤ ‖a‖ := by
    simpa only [norm_one] using le_of_tendsto' ht.norm a.norm_coe_le_norm
  exact h₁.trans hnorm.le

end Tridisk.UniformQuotient

