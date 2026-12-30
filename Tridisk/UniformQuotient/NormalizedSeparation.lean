import Tridisk.UniformQuotient.BoundedHolomorphic
import Tridisk.UniformQuotient.SequenceRecovery

/-! # Quotient from normalized strict evaluations

This theorem discharges the complete quotient step once the localized terms
and normalized strict evaluations have been constructed.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Tridisk.UniformQuotient

private theorem tendsto_complex_zero_of_norm_le {e : ℕ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (he : ∀ n, ‖e n‖ ≤ b n) :
    Tendsto e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  simpa only [dist_zero_right] using (he n).trans_lt hn

/-- A norm-one complemented isometric copy of bounded sequences modulo null
sequences, together with an attained norm-one representative. -/
def HasNormOneQuotientCopy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : Submodule ℂ F) : Prop :=
    ∃ (j : (BoundedSequences ⧸ nullSequences) →ₗᵢ[ℂ] (F ⧸ D.topologicalClosure))
      (p : (F ⧸ D.topologicalClosure) →L[ℂ] (F ⧸ D.topologicalClosure)),
      ‖p‖ = 1 ∧ Set.range p = Set.range j ∧ (∀ y, p (p y) = p y) ∧
      ∃ f : F, ‖f‖ = 1 ∧ Metric.infDist f (D.topologicalClosure : Set F) = 1

/-- A family of normalized strict evaluations with vanishing coordinate errors
gives the claimed isometric copy, projection, and distance-one representative. -/
theorem separation_of_normalized_evaluations
    {d : ℕ} (e : BoundedSequences →L[ℂ] BoundedHolomorphic d)
    (he : ∀ a, ‖e a‖ ≤ ‖a‖)
    (hfinite : ∀ n, e (singleSequence n) ∈ finiteSchurAgler d)
    (r : ℕ → BoundedHolomorphic d →L[ℂ] ℂ)
    (hr : ∀ n f, ‖r n f‖ ≤ ‖f‖)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop)
    (hvanish : ∀ n f C, UniformlyBoundedEvaluation f C → ‖r n f‖ ≤ C / M n)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (herror : ∀ n a, ‖r n (e a) - a n‖ ≤ ‖a‖ * ε n) :
    HasNormOneQuotientCopy (finiteSchurAgler d) := by
  refine separation_of_coordinate_recovery (finiteSchurAgler d) e he
    hfinite r hr ?_ ?_
  · rintro f ⟨C, _, hC⟩
    exact tendsto_complex_zero_of_norm_le (hM.const_div_atTop C) (fun n ↦ hvanish n f C hC)
  · intro a
    exact tendsto_complex_zero_of_norm_le (by simpa only [mul_zero] using hε.const_mul ‖a‖)
      (fun n ↦ herror n a)

end Tridisk.UniformQuotient

