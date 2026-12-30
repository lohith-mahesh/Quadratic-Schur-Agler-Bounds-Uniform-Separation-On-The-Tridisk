import Tridisk.UniformQuotient.SeparatedPeaks
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Uniform modulus and localization of the encoding peaks -/

open Complex Filter Metric Set
open scoped BigOperators Topology

noncomputable section

namespace Tridisk.UniformQuotient

private theorem sum_budget_range (N : ℕ) :
    ∑ n ∈ Finset.range N, peakBudget n = 1 / 2 - (1 / 2 : ℝ) ^ N / 2 := by
  induction N with
  | zero => simp
  | succ N h => rw [Finset.sum_range_succ, h]; simp only [peakBudget, pow_succ]; ring

private theorem sum_budget_le_half (s : Finset ℕ) :
    ∑ n ∈ s, peakBudget n ≤ 1 / 2 := by
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ (peakBudget_pos n).le)).trans ?_
  rw [sum_budget_range]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private theorem sum_budget_tail (s : Finset ℕ) (n : ℕ)
    (hs : ∀ i ∈ s, n < i) : ∑ i ∈ s, peakBudget i ≤ peakBudget n := by
  let N := max (s.sup id + 1) (n + 1)
  have hsub : s ⊆ Finset.Ico (n + 1) N := fun i hi ↦ Finset.mem_Ico.mpr
    ⟨hs i hi, (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le (le_max_left _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ (peakBudget_pos i).le)).trans ?_
  rw [Finset.sum_Ico_eq_sub _ (le_max_right (s.sup id + 1) (n + 1)),
    sum_budget_range, sum_budget_range, peakBudget, pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

/-- Scale a peak down by exactly the allowance for other peaks in its neighborhood. -/
def encodingPeak (n : ℕ) (z : ℂ) : ℂ :=
  ((1 - 2 * peakBudget n : ℝ) : ℂ) * (separatedPeak n).value z

private theorem norm_encodingPeak (n : ℕ) (z : ℂ) :
    ‖encodingPeak n z‖ = (1 - 2 * peakBudget n) * ‖(separatedPeak n).value z‖ := by
  rw [encodingPeak, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [peakBudget_le n] : 0 ≤ 1 - 2 * peakBudget n)]

theorem encodingPeak_norm_le_value (n : ℕ) (z : ℂ) :
    ‖encodingPeak n z‖ ≤ ‖(separatedPeak n).value z‖ := by
  rw [norm_encodingPeak]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [peakBudget_pos n])

theorem norm_encodingPeak_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖encodingPeak n z‖ ≤ 1 - 2 * peakBudget n := by
  rw [norm_encodingPeak]
  have hp := (separatedPeak n).compact_decay hz
  exact mul_le_of_le_one_right (by linarith [peakBudget_le n])
    (hp.trans (pow_le_one₀ (by positivity) (by linarith)))

theorem encodingPeak_at_center (n : ℕ) :
    encodingPeak n (separatedPeak n).center = ((1 - 2 * peakBudget n : ℝ) : ℂ) := by
  simp [encodingPeak]

theorem encodingPeak_continuous (n : ℕ) : Continuous (encodingPeak n) :=
  continuous_const.mul (separatedPeak n).continuous_value

theorem encodingPeak_analyticAt (n : ℕ) (z : ℂ) : AnalyticAt ℂ (encodingPeak n) z :=
  analyticAt_const.mul (polynomialPeak_analyticAt _ _ _ _)

private theorem sum_encodingPeak_before (s : Finset ℕ) (n : ℕ) {z : ℂ}
    (hz : z ∈ (separatedPeak n).neighborhood) (hs : ∀ i ∈ s, i < n) :
    ∑ i ∈ s, ‖encodingPeak i z‖ ≤ peakBudget n := by
  refine (Finset.sum_le_sum (fun i _ ↦ encodingPeak_norm_le_value i z)).trans ?_
  have hsub : s ⊆ Finset.range n := fun i hi ↦ Finset.mem_range.mpr (hs i hi)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ norm_nonneg ((separatedPeak i).value z))
  refine hb.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact separatedPeak_earlier n hz

private theorem sum_encodingPeak_after (s : Finset ℕ) (n : ℕ) {z : ℂ}
    (hz : z ∈ (separatedPeak n).neighborhood) (hz₁ : ‖z‖ ≤ 1) (hs : ∀ i ∈ s, n < i) :
    ∑ i ∈ s, ‖encodingPeak i z‖ ≤ peakBudget n := by
  refine (Finset.sum_le_sum (fun i hi ↦ (encodingPeak_norm_le_value i z).trans ?_)).trans
    (sum_budget_tail s n hs)
  refine (separatedPeak i).outside_bound hz₁ (fun h ↦ ?_)
  exact Set.disjoint_left.mp (separatedPeak_disjoint (hs i hi)) h hz

theorem sum_encodingPeak_elsewhere (s : Finset ℕ) (n : ℕ) {z : ℂ} (hz₁ : ‖z‖ ≤ 1)
    (hz : z ∈ (separatedPeak n).neighborhood) (hn : n ∉ s) :
    ∑ i ∈ s, ‖encodingPeak i z‖ ≤ 2 * peakBudget n := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun i ↦ i < n)]
  have hbefore := sum_encodingPeak_before (s.filter (fun i ↦ i < n)) n hz
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hafter := sum_encodingPeak_after (s.filter (fun i ↦ ¬i < n)) n hz hz₁ (fun i hi ↦
    (lt_of_le_of_ne (Nat.le_of_not_gt (Finset.mem_filter.mp hi).2) (fun heq ↦
      hn (heq ▸ (Finset.mem_filter.mp hi).1))))
  linarith

/-- At every point of the closed disk, the sum of moduli of any finite selection
of encoding peaks is at most one. -/
theorem sum_encodingPeak_norm_le_one (s : Finset ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ i ∈ s, ‖encodingPeak i z‖ ≤ 1 := by
  classical
  by_cases ha : ∃ n ∈ s, z ∈ (separatedPeak n).neighborhood
  · obtain ⟨n, hn, hzn⟩ := ha
    rw [← Finset.sum_erase_add _ _ hn]
    have hrest := sum_encodingPeak_elsewhere (s.erase n) n hz hzn (Finset.not_mem_erase _ _)
    linarith [norm_encodingPeak_bound n hz]
  · push_neg at ha
    have h := Finset.sum_le_sum (s := s) (fun i hi ↦
      (encodingPeak_norm_le_value i z).trans ((separatedPeak i).outside_bound hz (ha i hi)))
    linarith [h.trans (sum_budget_le_half s)]

/-- The absolute envelope on the closed disk survives passage to the infinite sum. -/
theorem tsum_encodingPeak_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑' n, ‖encodingPeak n z‖) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) (fun s ↦
    sum_encodingPeak_norm_le_one (Finset.range s) hz)

theorem encodingPeak_norm_summable {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n ↦ ‖encodingPeak n z‖) :=
  summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (fun s ↦
    sum_encodingPeak_norm_le_one (Finset.range s) hz)

end Tridisk.UniformQuotient

