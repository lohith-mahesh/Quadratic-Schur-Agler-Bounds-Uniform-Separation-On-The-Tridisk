import Tridisk.UniformQuotient.BoundedHolomorphic
import Tridisk.UniformQuotient.NormalSeries
import Tridisk.UniformQuotient.PeakEnvelope
import Tridisk.UniformQuotient.SequenceRecovery

/-! # Holomorphic coding with polynomial peaks

A family of bounded holomorphic summands dominated by the separated peaks
admits a contractive encoding of all bounded sequences. This uses local
uniform summability, not summability in the supremum norm.
-/

open Filter Set
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

/-- Holomorphic summands in which the coefficient of sequence position `n`
is localized by `encodingPeak n` in coordinate `i`. -/
structure PeakCoding (d : ℕ) (i : Fin d) where
  term : ℕ → HolomorphicPolydisk d
  pointwise_bound : ∀ n z, z ∈ OpenPolydisk d → ‖term n z‖ ≤ ‖encodingPeak n (z i)‖

namespace PeakCoding

variable {i : Fin d} (g : PeakCoding d i)

private def scaled (a : BoundedSequences) (n : ℕ) : HolomorphicPolydisk d :=
  ⟨fun z ↦ a n • g.term n z, analyticOnNhd_const.smul (g.term n).analytic⟩

private theorem term_norm_le (a : BoundedSequences) (n : ℕ) {z : Coordinates d}
    (hz : z ∈ OpenPolydisk d) :
    ‖g.scaled a n z‖ ≤ ‖a‖ * ‖encodingPeak n (z i)‖ := by
  rw [show g.scaled a n z = a n • g.term n z from rfl, norm_smul]
  exact mul_le_mul (a.norm_coe_le_norm n) (g.pointwise_bound n z hz) (norm_nonneg _) (norm_nonneg _)

private theorem norm_summable (a : BoundedSequences) {z : Coordinates d} (hz : z ∈ OpenPolydisk d) :
    Summable (fun n ↦ ‖g.scaled a n z‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ g.term_norm_le a n hz)
    ((encodingPeak_norm_summable (hz i).le).mul_left ‖a‖)

private def encodedRepresentative (a : BoundedSequences) : HolomorphicPolydisk d :=
  ⟨fun z ↦ ∑' n, g.scaled a n z, analyticOnNhd_tsum_of_polydisk_bounds (g.scaled a) <| by
    intro r hr hr'
    let t := (1 + r) / 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t < 1 := by dsimp [t]; linarith
    let b (n : ℕ) := ‖a‖ * t ^ n
    refine ⟨b, fun n ↦ by dsimp [b]; positivity,
      (summable_geometric_of_lt_one ht ht').mul_left ‖a‖, ?_⟩
    intro n z hz
    have hzU : z ∈ OpenPolydisk d := fun k ↦ (hz k).trans_lt hr'
    refine (g.term_norm_le a n hzU).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (encodingPeak_norm_le_value n (z i)).trans
      (((separatedPeak n).compact_decay (hzU i).le).trans ?_)
    exact pow_le_pow_left₀ (by positivity) (by dsimp [t]; linarith [hz i]) n⟩

private theorem norm_encodedRepresentative (a : BoundedSequences) {z : Coordinates d}
    (hz : z ∈ OpenPolydisk d) : ‖g.encodedRepresentative a z‖ ≤ ‖a‖ := by
  change ‖∑' n, g.scaled a n z‖ ≤ ‖a‖
  let h := encodingPeak_norm_summable (hz i).le
  calc
    _ ≤ ∑' n, ‖g.scaled a n z‖ := norm_tsum_le_tsum_norm (g.norm_summable a hz)
    _ ≤ ∑' n, ‖a‖ * ‖encodingPeak n (z i)‖ :=
      (g.norm_summable a hz).tsum_le_tsum (fun n ↦ g.term_norm_le a n hz) (h.mul_left ‖a‖)
    _ = ‖a‖ * ∑' n, ‖encodingPeak n (z i)‖ := h.tsum_mul_left ‖a‖
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (tsum_encodingPeak_norm_le_one (hz i).le)

private def encodedFunction (a : BoundedSequences) : BoundedHolomorphic d := by
  let f := g.encodedRepresentative a
  let cf : ContinuousMap (OpenPolydisk d) ℂ := ⟨fun z ↦ f z, f.analytic.continuousOn.restrict⟩
  refine ⟨BoundedContinuousFunction.mkOfBound cf (2 * ‖a‖) (fun z w ↦ ?_), ⟨f, fun _ ↦ rfl⟩⟩
  exact (dist_le_norm_add_norm (f z) (f w)).trans (by
    linarith [g.norm_encodedRepresentative a z.property, g.norm_encodedRepresentative a w.property])

private theorem encodedFunction_norm_le (a : BoundedSequences) : ‖g.encodedFunction a‖ ≤ ‖a‖ :=
  BoundedContinuousFunction.norm_le (norm_nonneg a) |>.mpr (fun z ↦
    g.norm_encodedRepresentative a z.property)

/-- Encoding a bounded sequence as the normally convergent holomorphic sum. -/
def encode : BoundedSequences →L[ℂ] BoundedHolomorphic d :=
  LinearMap.mkContinuous
    { toFun := g.encodedFunction
      map_add' := by
        intro a b
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (∑' n, (a + b) n • g.term n z) =
          (∑' n, a n • g.term n z) + ∑' n, b n • g.term n z
        simp only [BoundedContinuousFunction.add_apply, add_smul]
        exact (g.norm_summable a z.property).of_norm.tsum_add (g.norm_summable b z.property).of_norm
      map_smul' := by
        intro c a
        apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro z
        change (∑' n, (c • a) n • g.term n z) = c • ∑' n, a n • g.term n z
        calc
          _ = ∑' n, c • (a n • g.term n z) := by
            apply tsum_congr
            intro n
            simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc]
          _ = _ := (g.norm_summable a z.property).of_norm.tsum_const_smul c } 1
    (fun a ↦ by simpa only [one_mul] using g.encodedFunction_norm_le a)

theorem encode_norm_le (a : BoundedSequences) : ‖g.encode a‖ ≤ ‖a‖ :=
  g.encodedFunction_norm_le a

@[simp] theorem encode_apply (a : BoundedSequences) (z : OpenPolydisk d) :
    (g.encode a).val z = ∑' n, a n • g.term n z :=
  rfl

end PeakCoding
end
end Tridisk.UniformQuotient

