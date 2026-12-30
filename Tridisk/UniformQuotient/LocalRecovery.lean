import Tridisk.UniformQuotient.CodingWindow
import Tridisk.UniformQuotient.NormalizedSeparation
import Tridisk.UniformQuotient.PolydiskPullback

/-! # Recovery from localized near-norming evaluations -/

open Filter Set Metric
open scoped Topology

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d : ℕ} {i : Fin d}

private theorem tsum_local_recovery_bound (g : PeakCoding d i) (a : BoundedSequences)
    (n : ℕ) (z w : OpenPolydisk d) (p : BoundedHolomorphic d) (hp : ‖p‖ ≤ 1)
    (hz : z.val i ∈ (separatedPeak n).neighborhood)
    (hf : g.term n z = encodingPeak n (z.val i) * p.val w)
    (hpeak : ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n) :
    ‖(g.encode a).val z - a n • p.val w‖ ≤ 5 * peakBudget n * ‖a‖ := by
  have h := g.encode_sub_term_bound n a z hz
  have hpw := (p.val.norm_coe_le_norm w).trans hp
  have hdiff : ‖a n • g.term n z - a n • p.val w‖ ≤ 3 * peakBudget n * ‖a‖ := by
    rw [hf, smul_eq_mul, smul_eq_mul,
      show a n * (encodingPeak n (z.val i) * p.val w) - a n * p.val w =
        a n * (encodingPeak n (z.val i) - 1) * p.val w by ring, norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpw).trans
      ((mul_le_mul (a.norm_coe_le_norm n) hpeak (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a n • g.term n z) _).trans ?_
  nlinarith [h, hdiff]

/-- The normalized and rescaled functionals needed for recovering one sequence coordinate. -/
structure LocalRecovery (d : ℕ) where
  map : BoundedHolomorphic d →L[ℂ] ℂ
  rescaled : BoundedHolomorphic d →L[ℂ] ℂ
  pullbackMap : PolydiskMap d d
  rescaleMap : PolydiskMap d d
  polynomial : BoundedHolomorphic d
  map_bound : ∀ f, ‖map f‖ ≤ ‖f‖
  rescaled_bound : ∀ f, ‖rescaled f‖ ≤ 2 * ‖f‖
  eval_consistent : ∀ f, map f = rescaled (rescaleMap.pullback f)
  polynomial_bound : ‖polynomial‖ ≤ 1

/-- The scalar local window controls the recovery error on all bounded sequences. -/
theorem localRecovery_error (g : PeakCoding d i) (n : ℕ) (R : LocalRecovery d)
    (hnorming : ‖R.map R.polynomial - 1‖ ≤ peakBudget n)
    (hwindow : ∀ w : OpenPolydisk d,
      let z := R.pullbackMap.mapOpen (R.rescaleMap.mapOpen w)
      z.val i ∈ (separatedPeak n).neighborhood ∧
      g.term n z = encodingPeak n (z.val i) * R.polynomial.val (R.rescaleMap.mapOpen w) ∧
      ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n)
    (a : BoundedSequences) :
    ‖R.map (R.pullbackMap.pullback (g.encode a)) - a n‖ ≤ (11 * peakBudget n) * ‖a‖ := by
  let f := R.rescaleMap.pullback (R.pullbackMap.pullback (g.encode a)) -
    a n • R.rescaleMap.pullback R.polynomial
  have hf : ‖f‖ ≤ 5 * peakBudget n * ‖a‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (by norm_num) (peakBudget_pos n).le) (norm_nonneg _))).mpr fun w ↦ ?_
    obtain ⟨h₁, h₂, h₃⟩ := hwindow w
    exact tsum_local_recovery_bound g a n _ _ R.polynomial R.polynomial_bound h₁ h₂ h₃
  have hrescale := R.rescaled_bound f
  have he : R.rescaled f = R.map (R.pullbackMap.pullback (g.encode a)) - a n • R.map R.polynomial := by
    simp only [f, map_sub, map_smul, ← R.eval_consistent]
  have hfirst : ‖R.map (R.pullbackMap.pullback (g.encode a)) - a n • R.map R.polynomial‖ ≤
      10 * peakBudget n * ‖a‖ := by
    rw [← he]
    linarith
  have hsecond : ‖a n • R.map R.polynomial - a n‖ ≤ peakBudget n * ‖a‖ := by
    rw [show a n • R.map R.polynomial - a n = a n • (R.map R.polynomial - 1) by
      simp only [smul_eq_mul]
      ring, norm_smul]
    exact (mul_le_mul (a.norm_coe_le_norm n) hnorming (norm_nonneg _) (norm_nonneg _)).trans_eq
      (mul_comm _ _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a n • R.map R.polynomial) _).trans (by linarith)

/-- A localized family with the rescaled evaluation bounds gives the norm-one
quotient copy. The parameter `M n` is the pre-normalization evaluation norm. -/
theorem separation_of_local_recoveries (g : PeakCoding d i)
    (R : ℕ → LocalRecovery d) (M : ℕ → ℝ) (hM : Tendsto M atTop atTop)
    (hfinite : ∀ n, g.encode (singleSequence n) ∈ finiteSchurAgler d)
    (hnorming : ∀ n, ‖(R n).map (R n).polynomial - 1‖ ≤ peakBudget n)
    (hwindow : ∀ n (w : OpenPolydisk d),
      let z := (R n).pullbackMap.mapOpen ((R n).rescaleMap.mapOpen w)
      z.val i ∈ (separatedPeak n).neighborhood ∧
      g.term n z = encodingPeak n (z.val i) * (R n).polynomial.val ((R n).rescaleMap.mapOpen w) ∧
      ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n)
    (hvanish : ∀ n f C, UniformlyBoundedEvaluation f C →
      ‖(R n).map ((R n).pullbackMap.pullback f)‖ ≤ C / M n) :
    HasNormOneQuotientCopy (finiteSchurAgler d) := by
  let r (n : ℕ) : BoundedHolomorphic d →L[ℂ] ℂ := (R n).map.comp (R n).pullbackMap.pullback
  have hr (n : ℕ) (f : BoundedHolomorphic d) : ‖r n f‖ ≤ ‖f‖ :=
    ((R n).map_bound _).trans ((R n).pullbackMap.pullback_norm_le f)
  refine separation_of_normalized_evaluations g.encode g.encode_norm_le hfinite r hr M hM hvanish
    (fun n ↦ 11 * peakBudget n) (by simpa only [mul_zero] using tendsto_peakBudget.const_mul 11) ?_
  intro n a
  simpa only [mul_comm ‖a‖] using localRecovery_error g n (R n) (hnorming n) (hwindow n) a


end Tridisk.UniformQuotient

