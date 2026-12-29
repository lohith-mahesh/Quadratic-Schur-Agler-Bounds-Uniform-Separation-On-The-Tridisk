import Tridisk.FiniteMoments.FejerCorners
import Tridisk.FiniteMoments.GramMaximum
import Tridisk.Foundations.UnitCorners
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global finite coefficient test for polynomials

Every polynomial corner is a limit of corners of jointly nilpotent graded
lifts. Together with exact optimization at each cutoff, this identifies the
Schur–Agler norm with the supremum of the finite coefficient tests.
-/

namespace Tridisk.FiniteMoments

open Filter
open scoped InnerProductSpace Topology ENNReal

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem tendsto_fejerWeight (k : ℕ) :
    Tendsto (fun n : ℕ => (↑(n - k : ℕ) : ℂ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat k)
  have hl : Tendsto (fun n : ℕ => (↑(n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hk : k ≤ n := (le_max_left ..).trans hn
    have hn1 : 1 ≤ n := (le_max_right ..).trans hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [Nat.cast_sub hk, sub_div, div_self hn0]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one] using hl.ofReal

theorem fejerCorner_tendsto (p : Polynomial d) (T : ContractionTuple d E) (x y : E) :
    Tendsto (fun n => fejerCorner n p T x y) atTop (𝓝 ⟪y, evaluate p T x⟫_ℂ) := by
  simp only [fejerCorner_formula, evaluate, MvPolynomial.sum_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right]
  apply tendsto_finset_sum
  intro m _
  simpa only [one_mul] using
    (tendsto_fejerWeight (degree (m : Exponent d))).mul_const
      (MvPolynomial.coeff m p * ⟪y, (List.ofFn fun i => T.operator i ^ m i).prod x⟫_ℂ)

/-- The optimized finite coefficient test, written as a supremum. -/
noncomputable def finiteCoefficientTest (N : ℕ) (p : Polynomial d) : ℝ≥0∞ :=
  ⨆ G : {G : Gram d N // IsFeasibleGram G},
    ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector N p)))

theorem finiteCoefficientTest_le (N : ℕ) (p : Polynomial d) :
    finiteCoefficientTest N p ≤ schurAglerNorm p :=
  iSup_le fun G => gramMoment_le_schurAglerNorm G.property p

theorem nilpotent_norm_le_finiteCoefficientTest (N : ℕ) (p : Polynomial d)
    (T : ContractionTuple d E) (hT : JointlyNilpotent T N) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ finiteCoefficientTest N p := by
  obtain ⟨G, hG, _, _, h⟩ := nilpotent_norm_max N p
  exact (ENNReal.ofReal_le_ofReal (h E T hT)).trans
    (le_iSup (fun H : {G : Gram d N // IsFeasibleGram G} =>
      ENNReal.ofReal (Real.sqrt (gramEnergy H.val (polynomialVector N p)))) ⟨G, hG⟩)

theorem evaluate_le_iSup_finiteCoefficientTest (p : Polynomial d) (T : ContractionTuple d E) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ ⨆ N, finiteCoefficientTest N p := by
  let B := ⨆ N, finiteCoefficientTest N p
  by_cases hB : B = ⊤
  · change ENNReal.ofReal ‖evaluate p T‖ ≤ B
    rw [hB]
    exact le_top
  · change ENNReal.ofReal ‖evaluate p T‖ ≤ B
    rw [ENNReal.ofReal_le_iff_le_toReal hB]
    apply norm_le_of_unit_corners _ ENNReal.toReal_nonneg
    intro x y hx hy
    have hLim := (fejerCorner_tendsto p T x y).comp (tendsto_add_atTop_nat 1)
    apply le_of_tendsto hLim.norm
    refine Eventually.of_forall fun N => ?_
    have hF : ENNReal.ofReal ‖evaluate p (gradeTuple (N + 1) T)‖ ≤ B :=
      (nilpotent_norm_le_finiteCoefficientTest N p _ (gradeTuple_jointlyNilpotent T)).trans
        (le_iSup (fun N => finiteCoefficientTest N p) N)
    exact (fejerCorner_norm_le (Nat.zero_lt_succ N) p T hx hy).trans
      ((ENNReal.ofReal_le_iff_le_toReal hB).mp hF)

/-- Proposition 2.1 for polynomials: all degree-cutoff tests recover the norm. -/
theorem schurAglerNorm_eq_iSup_finiteCoefficientTest (p : Polynomial d) :
    schurAglerNorm p = ⨆ N, finiteCoefficientTest N p := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨E, g, h, hComplete, T, rfl⟩
    letI := g
    letI := h
    exact evaluate_le_iSup_finiteCoefficientTest p T
  · exact iSup_le fun N => finiteCoefficientTest_le N p

theorem exists_finiteCoefficientTest_gt (p : Polynomial d) {r : ℝ≥0∞}
    (h : r < schurAglerNorm p) : ∃ N, r < finiteCoefficientTest N p := by
  rw [schurAglerNorm_eq_iSup_finiteCoefficientTest] at h
  by_contra! hn
  exact (not_le_of_gt h) (iSup_le hn)

end Tridisk.FiniteMoments
