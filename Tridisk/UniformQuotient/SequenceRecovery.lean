import Tridisk.UniformQuotient.QuotientRetraction

/-! # Bounded sequence recovery

The separation criterion isolates the uniform estimates needed for the holomorphic
application. It applies to a contractive encoder, a uniformly bounded family of
recoveries, and any dense linear subspace on which the recoveries tend to zero.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Tridisk.UniformQuotient

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Bundle a family of contractive scalar functionals into a bounded-sequence map. -/
def recover (r : ℕ → F →L[ℂ] ℂ) (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖) :
    F →L[ℂ] BoundedSequences :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.mkOfDiscrete (fun n ↦ r n f) (2 * ‖f‖)
        (fun m n ↦ (dist_le_norm_add_norm _ _).trans (by linarith [hr m f, hr n f]))
      map_add' := fun f g ↦ BoundedContinuousFunction.ext (fun n ↦ (r n).map_add f g)
      map_smul' := fun z f ↦ BoundedContinuousFunction.ext (fun n ↦ (r n).map_smul z f) } 1
    (by
      intro f
      simp only [one_mul]
      exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun n ↦ hr n f))

@[simp] theorem recover_apply (r : ℕ → F →L[ℂ] ℂ) (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖)
    (f : F) (n : ℕ) : recover r hr f n = r n f :=
  rfl

theorem recover_norm_le (r : ℕ → F →L[ℂ] ℂ) (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖) (f : F) :
    ‖recover r hr f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun n ↦ hr n f)

/-- The finitely supported coordinate sequence with one at `n`. -/
def singleSequence (n : ℕ) : BoundedSequences :=
  BoundedContinuousFunction.mkOfDiscrete (fun j ↦ if j = n then 1 else 0) 2 (fun j k ↦ by
    change dist (if j = n then (1 : ℂ) else 0) (if k = n then (1 : ℂ) else 0) ≤ 2
    split_ifs <;> norm_num [dist_eq_norm])

@[simp] theorem singleSequence_apply (n j : ℕ) :
    singleSequence n j = if j = n then 1 else 0 :=
  rfl

private def truncate (a : BoundedSequences) (N : ℕ) : BoundedSequences :=
  ∑ n ∈ Finset.range N, a n • singleSequence n

private theorem truncate_apply (a : BoundedSequences) (N j : ℕ) :
    truncate a N j = if j < N then a j else 0 := by
  classical
  simp only [truncate, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    singleSequence_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem tendsto_truncate {a : BoundedSequences} (ha : a ∈ nullSequences) :
    Tendsto (truncate a) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht := (Metric.tendsto_atTop.mp ((mem_nullSequences a).mp ha)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := ht
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun j ↦ ?_)).trans_lt (half_lt_self hε)
  rw [BoundedContinuousFunction.sub_apply, truncate_apply]
  split_ifs with hj
  · simp [(half_pos hε).le]
  · rw [zero_sub, norm_neg]
    simpa only [dist_zero_right] using (hN j (hn.trans (Nat.le_of_not_gt hj))).le

theorem encode_null_mem_closure
    (D : Submodule ℂ F) (e : BoundedSequences →L[ℂ] F)
    (hD : ∀ n, e (singleSequence n) ∈ D) :
    ∀ a ∈ nullSequences, e a ∈ D.topologicalClosure := by
  intro a ha
  have hlim := (e.continuous.tendsto a).comp (tendsto_truncate ha)
  apply D.isClosed_topologicalClosure.mem_of_tendsto hlim
  filter_upwards with N
  apply D.le_topologicalClosure
  change e (truncate a N) ∈ D
  rw [truncate, map_sum]
  exact D.sum_mem (fun n _ ↦ by simpa only [map_smul] using D.smul_mem (a n) (hD n))

theorem recover_closure_mem_null
    (D : Submodule ℂ F) (r : ℕ → F →L[ℂ] ℂ) (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖)
    (hD : ∀ f ∈ D, Tendsto (fun n ↦ r n f) atTop (𝓝 0)) :
    ∀ f ∈ D.topologicalClosure, recover r hr f ∈ nullSequences := by
  intro f hf
  have hc : IsClosed ((recover r hr) ⁻¹' (nullSequences : Set BoundedSequences)) :=
    isClosed_nullSequences.preimage (recover r hr).continuous
  have hsub : (D : Set F) ⊆ (recover r hr) ⁻¹' (nullSequences : Set BoundedSequences) :=
    fun z hz ↦ (mem_nullSequences _).mpr (hD z hz)
  exact closure_minimal hsub hc (show f ∈ closure (D : Set F) from hf)

/-- A coordinatewise vanishing recovery error gives an isometric quotient encoding,
a norm-one projection onto its range, and an attained norm-one representative. -/
theorem separation_of_coordinate_recovery
    (D : Submodule ℂ F)
    (e : BoundedSequences →L[ℂ] F) (he : ∀ a, ‖e a‖ ≤ ‖a‖)
    (hD : ∀ n, e (singleSequence n) ∈ D)
    (r : ℕ → F →L[ℂ] ℂ) (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖)
    (hrD : ∀ f ∈ D, Tendsto (fun n ↦ r n f) atTop (𝓝 0))
    (hre : ∀ a, Tendsto (fun n ↦ r n (e a) - a n) atTop (𝓝 0)) :
    ∃ (i : (BoundedSequences ⧸ nullSequences) →ₗᵢ[ℂ] (F ⧸ D.topologicalClosure))
      (p : (F ⧸ D.topologicalClosure) →L[ℂ] (F ⧸ D.topologicalClosure)),
      ‖p‖ = 1 ∧ Set.range p = Set.range i ∧ (∀ y, p (p y) = p y) ∧
      ∃ f : F, ‖f‖ = 1 ∧ Metric.infDist f (D.topologicalClosure : Set F) = 1 := by
  let q := recover r hr
  have hq := recover_norm_le r hr
  have henc := encode_null_mem_closure D e hD
  have hrec := recover_closure_mem_null D r hr hrD
  have hright (a : BoundedSequences) : q (e a) - a ∈ nullSequences :=
    (mem_nullSequences _).mpr (hre a)
  exact ⟨quotientIsometry nullSequences D.topologicalClosure e q he hq henc hrec hright,
    quotientProjection nullSequences D.topologicalClosure e q he hq henc hrec,
    quotientProjection_norm_one nullSequences D.topologicalClosure e q he hq henc hrec hright
      norm_mk_one_nullSequences,
    quotientProjection_range nullSequences D.topologicalClosure e q he hq henc hrec hright,
    quotientProjection_idempotent nullSequences D.topologicalClosure e q he hq henc hrec hright,
    e 1, quotientProjection_attained nullSequences D.topologicalClosure e q he hq henc hrec hright
      norm_one norm_mk_one_nullSequences⟩

end Tridisk.UniformQuotient

