import Tridisk.UniformQuotient.HolomorphicEncoding
import Tridisk.UniformQuotient.PeakWindows

/-! The scalar recovery error in the neighborhood of the selected peak. -/

open Complex Metric

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d : ℕ} {i : Fin d} (g : PeakCoding d i)

/-- Encoding a single-coordinate sequence returns its selected holomorphic term. -/
theorem PeakCoding.encode_single_apply (n : ℕ) (z : OpenPolydisk d) :
    (g.encode (singleSequence n)).val z = g.term n z := by
  rw [g.encode_apply, tsum_eq_single n]
  · simp
  · intro j hj
    simp [hj]

private theorem PeakCoding.term_norm_bound (n : ℕ) (a : BoundedSequences) (z : OpenPolydisk d) :
    ‖a n • g.term n z‖ ≤ ‖a‖ * ‖encodingPeak n (z.val i)‖ := by
  rw [norm_smul]
  exact mul_le_mul (a.norm_coe_le_norm _) (g.pointwise_bound n z z.property)
    (norm_nonneg _) (norm_nonneg _)

/-- On the selected neighborhood, all other coefficients contribute at most twice
the selected peak's budget times the norm of the input sequence. -/
theorem PeakCoding.encode_sub_term_bound (n : ℕ) (a : BoundedSequences) (z : OpenPolydisk d)
    (hz : z.val i ∈ (separatedPeak n).neighborhood) :
    ‖(g.encode a).val z - a n • g.term n z‖ ≤ ‖a‖ * (2 * peakBudget n) := by
  have hjS := encodingPeak_norm_summable (z.property i).le
  have hS : Summable (fun j ↦ ‖a j • g.term j z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ g.term_norm_bound j a z)
      (hjS.mul_left ‖a‖)
  let e (j : ℕ) : ℝ := if j = n then 0 else ‖encodingPeak j (z.val i)‖
  have hES : Summable e :=
    Summable.of_nonneg_of_le (fun j ↦ by unfold e; split_ifs <;> positivity)
      (fun j ↦ by unfold e; split_ifs <;> simp) hjS
  let q (j : ℕ) : ℂ := if j = n then 0 else a j • g.term j z
  have hqPoint (j : ℕ) : ‖q j‖ ≤ ‖a‖ * e j := by
    dsimp [q, e]
    split_ifs
    · simp
    · exact g.term_norm_bound j a z
  have hqS : Summable (fun j ↦ ‖q j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hqPoint (hES.mul_left ‖a‖)
  rw [g.encode_apply, hS.of_norm.tsum_eq_add_tsum_ite n, add_sub_cancel_left]
  change ‖∑' j, q j‖ ≤ _
  calc
    _ ≤ ∑' j, ‖q j‖ := norm_tsum_le_tsum_norm hqS
    _ ≤ ∑' j, ‖a‖ * e j := hqS.tsum_le_tsum hqPoint (hES.mul_left ‖a‖)
    _ = ‖a‖ * ∑' j, e j := hES.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (tsum_encodingPeak_others_le n (z.property i).le hz) (norm_nonneg _)

end Tridisk.UniformQuotient

