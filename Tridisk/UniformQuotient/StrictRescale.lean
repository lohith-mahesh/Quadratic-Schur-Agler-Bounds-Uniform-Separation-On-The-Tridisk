import Tridisk.UniformQuotient.TupleTaylorRescale
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continuity of strict evaluation under a slight scalar enlargement. -/

open Complex Filter Set Metric
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H]

private theorem summable_block_majorant (d : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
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

/-- The scalar supremum-normalized evaluation norm grows by at most a factor two under
a sufficiently small strict enlargement of a tuple. The Taylor bound is uniform over the scalar unit ball. -/
theorem exists_rescale_eval_le_double (T : ContractionTuple d H)
    (hT : ∀ i, ‖T.operator i‖ < 1)
    (hM : 0 < ‖strictEvaluation T hT‖) :
    ∃ (a : ℝ) (ha : 1 < a) (h : ∀ i, a * ‖T.operator i‖ < 1)
      (hS : ∀ i, ‖(rescaleTuple T a (zero_le_one.trans ha.le) (fun i ↦ (h i).le)).operator i‖ < 1),
      ‖strictEvaluation (rescaleTuple T a (zero_le_one.trans ha.le) (fun i ↦ (h i).le)) hS‖ ≤
        2 * ‖strictEvaluation T hT‖ := by
  obtain ⟨r, hr, hr', hTr⟩ := strict_tuple_radius T hT
  let s := (1 + r) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  let q := r / s
  have hq : 0 < q := div_pos hr hs
  have hq' : q < 1 := (div_lt_one hs).mpr hrs
  let a₀ := (1 + q⁻¹) / 2
  have ha₀ : 1 < a₀ := by dsimp [a₀]; linarith [((one_lt_inv₀ hq).mpr hq')]
  have haq : a₀ * q < 1 := by
    dsimp [a₀]
    rw [div_mul_eq_mul_div, add_mul, one_mul, inv_mul_cancel₀ hq.ne']
    linarith
  have hqr : a₀ * r < s := by
    exact (div_lt_one hs).mp (by simpa only [q, mul_div_assoc] using haq)
  let w (k : ℕ) : ℝ := (k + 1 : ℝ) ^ d * q ^ k
  let b (k : ℕ) : ℝ := (k + 1 : ℝ) ^ d * (a₀ * q) ^ k
  let g (a : ℝ) (k : ℕ) : ℝ := |a ^ k - 1| * w k
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hb : Summable b := summable_block_majorant d (mul_pos (zero_lt_one.trans ha₀) hq) haq
  have hgBound {a : ℝ} (ha : a ∈ Ioo 1 a₀) (k : ℕ) : g a k ≤ b k := by
    have hpow : 1 ≤ a ^ k := one_le_pow₀ ha.1.le
    dsimp [g, b, w]
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), mul_pow]
    calc
      _ ≤ a₀ ^ k * ((k + 1 : ℝ) ^ d * q ^ k) := by
        apply mul_le_mul_of_nonneg_right _ (hw k)
        exact (sub_le_self _ zero_le_one).trans
          (pow_le_pow_left₀ (zero_le_one.trans ha.1.le) ha.2.le _)
      _ = _ := by ring
  let l := 𝓝[Ioo 1 a₀] (1 : ℝ)
  have hlNb : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo ha₀.ne]
    exact ⟨le_rfl, ha₀.le⟩)
  letI : l.NeBot := hlNb
  have hlim (k : ℕ) : Tendsto (fun a : ℝ ↦ g a k) l (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun a : ℝ ↦ g a k) :=
      (((continuous_id.pow k).sub continuous_const).abs).mul continuous_const
    have hcv : ContinuousWithinAt (fun a : ℝ ↦ g a k) (Ioo (1 : ℝ) a₀) 1 :=
      hc.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt, l, g] using hcv
  have ht : Tendsto (fun a ↦ ∑' k, g a k) l (𝓝 0) := by
    have hdom : ∀ᶠ a in l, ∀ k, ‖g a k‖ ≤ b k := by
      filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo 1 a₀)] with a ha k
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw _))]
      exact hgBound ha k
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := g) (g := fun _ ↦ (0 : ℝ)) hb hlim hdom)
  let M := ‖strictEvaluation T hT‖
  obtain ⟨a, ha, haM⟩ : ∃ a ∈ Ioo (1 : ℝ) a₀, (∑' k, g a k) < M := by
    have haEv : ∀ᶠ a in l, a ∈ Ioo 1 a₀ := self_mem_nhdsWithin
    exact (haEv.and (ht.eventually (gt_mem_nhds hM))).exists
  have haT (i : Fin d) : a * ‖T.operator i‖ < 1 :=
    ((mul_le_mul_of_nonneg_left (hTr i) (zero_le_one.trans ha.1.le)).trans
      (mul_le_mul_of_nonneg_right ha.2.le hr.le)).trans_lt (hqr.trans hs')
  let S := rescaleTuple T a (zero_le_one.trans ha.1.le) (fun i ↦ (haT i).le)
  have hS (i : Fin d) : ‖S.operator i‖ < 1 := by
    change ‖(a : ℂ) • T.operator i‖ < 1
    refine (norm_smul_le (a : ℂ) (T.operator i)).trans_lt ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ha.1)] using haT i
  refine ⟨a, ha.1, haT, hS, ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f ↦ ?_)⟩
  have hG : Summable (g a) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (hw _)) (fun k ↦ hgBound ha k) hb
  have hdiff_bound (k : ℕ) :
      ‖evaluate (taylorBlocks f.representative k) S -
          evaluate (taylorBlocks f.representative k) T‖ ≤ g a k * ‖f‖ := by
    rw [taylorEval_rescale T a ha.1 (fun j ↦ (haT j).le) f.representative k]
    have he :
        (a : ℂ) ^ k • evaluate (taylorBlocks f.representative k) T -
          evaluate (taylorBlocks f.representative k) T =
        ((a : ℂ) ^ k - 1) • evaluate (taylorBlocks f.representative k) T := by
      rw [sub_smul, one_smul]
    rw [he]
    refine (norm_smul_le ((a : ℂ) ^ k - 1) (evaluate (taylorBlocks f.representative k) T)).trans ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h := norm_taylor_evaluation T f k hr.le hs hs' hTr
    simpa only [g, w, mul_assoc] using (mul_le_mul_of_nonneg_left h (abs_nonneg (a ^ k - 1)))
  have hAbs : Summable (fun k ↦ ‖evaluate (taylorBlocks f.representative k) S -
      evaluate (taylorBlocks f.representative k) T‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_bound (hG.mul_right ‖f‖)
  have hdiff : ‖strictEvaluation S hS f - strictEvaluation T hT f‖ ≤ M * ‖f‖ := by
    simp only [strictEvaluation_apply, evaluateHolomorphic]
    rw [← (evaluateHolomorphic_norm_summable f.representative S hS).of_norm.tsum_sub
      (evaluateHolomorphic_norm_summable f.representative T hT).of_norm]
    exact ((norm_tsum_le_tsum_norm hAbs).trans
      (hAbs.tsum_le_tsum hdiff_bound (hG.mul_right ‖f‖))).trans
      ((hG.tsum_mul_right ‖f‖).trans_le (mul_le_mul_of_nonneg_right haM.le (norm_nonneg _)))
  calc
    ‖strictEvaluation S hS f‖ ≤ ‖strictEvaluation T hT f‖ +
        ‖strictEvaluation S hS f - strictEvaluation T hT f‖ := by
      have he : strictEvaluation T hT f + (strictEvaluation S hS f - strictEvaluation T hT f) =
        strictEvaluation S hS f := by abel
      simpa only [he] using norm_add_le (strictEvaluation T hT f)
        (strictEvaluation S hS f - strictEvaluation T hT f)
    _ ≤ M * ‖f‖ + M * ‖f‖ := add_le_add ((strictEvaluation T hT).le_opNorm f) hdiff
    _ = _ := by dsimp [M]; ring

end
end Tridisk.UniformQuotient

