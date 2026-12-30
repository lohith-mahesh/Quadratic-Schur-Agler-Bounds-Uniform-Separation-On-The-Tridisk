import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.Constructions

/-! # Localized polynomial peaks

The factor `(1 - z ^ m) / 2` vanishes at the common accumulation point
without lowering the peak at `ζ`, because `ζ ^ m = -1`. The other factor,
raised to a sufficiently high power, localizes the polynomial near `ζ`.
-/

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

noncomputable section

namespace Tridisk.UniformQuotient

/-- The midpoint between one and the rotation sending `ζ` to one. -/
def peakBase (ζ z : ℂ) : ℂ := (1 + conj ζ * z) / 2

/-- A polynomial peak with an exact zero at one. -/
def polynomialPeak (ζ : ℂ) (m k : ℕ) (z : ℂ) : ℂ :=
  peakBase ζ z ^ k * ((1 - z ^ m) / 2)

theorem peakBase_norm_le {ζ z : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖peakBase ζ z‖ ≤ (1 + ‖z‖) / 2 := by
  rw [peakBase, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le 1 _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_conj, hζ, one_mul])

private theorem conj_mul_self_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
  norm_num

theorem peakBase_at_center {ζ : ℂ} (hζ : ‖ζ‖ = 1) : peakBase ζ ζ = 1 := by
  norm_num [peakBase, conj_mul_self_of_norm_one hζ]

theorem peakBase_norm_lt {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ ζ) :
    ‖peakBase ζ z‖ < 1 := by
  let w := conj ζ * z
  have hw : ‖w‖ ≤ 1 := by simpa [w, norm_mul, Complex.norm_conj, hζ] using hz
  have hwne : (1 : ℂ) - w ≠ 0 := by
    intro h
    apply hne
    have hc := sub_eq_zero.mp h
    have hcc : conj ζ * z = conj ζ * ζ :=
      hc.symm.trans (conj_mul_self_of_norm_one hζ).symm
    exact mul_left_cancel₀ (by simp [← norm_ne_zero_iff, hζ]) hcc
  have hp := parallelogram_law_with_norm ℂ 1 w
  have hsub := norm_pos_iff.mpr hwne
  have hadd : ‖(1 : ℂ) + w‖ < 2 := by
    rw [norm_one] at hp
    nlinarith [mul_self_le_mul_self (norm_nonneg w) hw, sq_nonneg (‖(1 : ℂ) + w‖ - 2)]
  rw [peakBase, norm_div, Complex.norm_ofNat]
  exact (div_lt_one (by norm_num)).2 hadd

private theorem cutoffFactor_norm_le (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z ^ m) / 2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
  have h := norm_sub_le (1 : ℂ) (z ^ m)
  rw [norm_one, norm_pow] at h
  linarith [pow_le_one₀ (norm_nonneg z) hz (n := m)]

theorem polynomialPeak_norm_le_pow {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ ≤ 1)
    (m k : ℕ) : ‖polynomialPeak ζ m k z‖ ≤ ((1 + ‖z‖) / 2) ^ k := by
  rw [polynomialPeak, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (cutoffFactor_norm_le m hz)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (peakBase_norm_le hζ) _)

theorem polynomialPeak_at_center {ζ : ℂ} (hζ : ‖ζ‖ = 1) {m : ℕ} (hm : ζ ^ m = -1) (k : ℕ) :
    polynomialPeak ζ m k ζ = 1 := by
  norm_num [polynomialPeak, peakBase_at_center hζ, hm]

@[simp] theorem polynomialPeak_at_accumulation (ζ : ℂ) (m k : ℕ) :
    polynomialPeak ζ m k 1 = 0 := by simp [polynomialPeak]

theorem polynomialPeak_continuous (ζ : ℂ) (m k : ℕ) :
    Continuous (polynomialPeak ζ m k) := by
  unfold polynomialPeak peakBase
  fun_prop

theorem polynomialPeak_analyticAt (ζ : ℂ) (m k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (polynomialPeak ζ m k) z := by
  unfold polynomialPeak peakBase
  simp only [div_eq_mul_inv]
  apply AnalyticAt.mul
  · apply AnalyticAt.pow
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
  · exact (analyticAt_const.sub (analyticAt_id.pow _)).mul analyticAt_const

theorem exists_polynomialPeak_small_off {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (m : ℕ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, ∀ z, ‖z‖ ≤ 1 → r ≤ dist z ζ → ‖polynomialPeak ζ m k z‖ ≤ ε := by
  let D := closedBall 0 1 ∩ (ball ζ r)ᶜ
  have hc : IsCompact D := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  by_cases hD : D.Nonempty
  · have hf : Continuous (peakBase ζ) := by unfold peakBase; fun_prop
    obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hD hf.norm.continuousOn
    have hw₁ : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw.1
    have hw₂ : w ≠ ζ := by
      intro h
      exact hw.2 (h ▸ mem_ball_self hr)
    have hlt := peakBase_norm_lt hζ hw₁ hw₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt) ε hε
    refine ⟨max N K, le_max_right _ _, fun z hz hd ↦ ?_⟩
    have hzD : z ∈ D := ⟨mem_closedBall_zero_iff.mpr hz, fun h ↦ (not_lt.mpr hd) h⟩
    rw [polynomialPeak, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (cutoffFactor_norm_le m hz)).trans ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (hmax hzD) _).trans (by
      simpa only [dist_zero_right, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
        (hN _ (le_max_left _ _)).le)
  · refine ⟨K, le_rfl, fun z hz hd ↦ (hD ⟨z, mem_closedBall_zero_iff.mpr hz, ?_⟩).elim⟩
    exact fun h ↦ (not_lt.mpr hd) h

/-- Unit roots of minus one approaching one through distinct nontrivial points. -/
def peakCenter (n : ℕ) : ℂ := exp (((Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) * I)

theorem peakCenter_norm (n : ℕ) : ‖peakCenter n‖ = 1 := by
  rw [peakCenter, Complex.norm_exp]
  have h : ((↑(Real.pi / (n + 1 : ℝ)) : ℂ) * I).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_im, I_re, I_im]
    ring
  rw [h, Real.exp_zero]

theorem peakCenter_pow (n : ℕ) : peakCenter n ^ (n + 1) = -1 := by
  rw [peakCenter, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn]

theorem peakCenter_ne_one (n : ℕ) : peakCenter n ≠ 1 := by
  intro h
  have := peakCenter_pow n
  rw [h, one_pow] at this
  norm_num at this

theorem tendsto_peakCenter : Tendsto peakCenter atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat Real.pi).comp
    (tendsto_add_atTop_nat 1)
  have hc := (Complex.continuous_ofReal.tendsto 0).comp h
  have hi := hc.mul_const I
  have h' : Tendsto (fun n : ℕ ↦ (↑(Real.pi / ((n : ℝ) + 1)) : ℂ) * I) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hi
  change Tendsto (Complex.exp ∘ (fun n : ℕ ↦ (↑(Real.pi / ((n : ℝ) + 1)) : ℂ) * I)) atTop (𝓝 1)
  simpa only [Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h'


end Tridisk.UniformQuotient

