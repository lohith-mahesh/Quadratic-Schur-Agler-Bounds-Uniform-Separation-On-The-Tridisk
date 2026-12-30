import Tridisk.FiniteMoments.SpectralGrid
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Fixed-radius grid convergence -/

namespace Tridisk.FiniteMoments.Grid

open Filter
open scoped Topology ENNReal

theorem finiteCoefficientTest_monotone {d : ℕ} (p : Polynomial d) :
    Monotone (fun N => finiteCoefficientTest N p) := by
  intro N M hNM
  change (⨆ G : {G : Gram d N // IsFeasibleGram G},
    ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector N p)))) ≤ finiteCoefficientTest M p
  apply iSup_le
  rintro ⟨G, hG⟩
  rw [← evaluate_gramUnit_norm_sq hG, Real.sqrt_sq (norm_nonneg _)]
  have hT : JointlyNilpotent (gramTuple hG) M := fun w hw =>
    hilbertWord_eq_zero hG w (hNM.trans_lt hw)
  have hco := nilpotent_norm_le_finiteCoefficientTest M p (gramTuple hG) hT
  exact (ENNReal.ofReal_le_ofReal (by
    simpa only [gramUnit_norm, mul_one] using (evaluate p (gramTuple hG)).le_opNorm (gramUnit hG))).trans hco

theorem finiteCoefficientTest_tendsto {d : ℕ} (p : Polynomial d) :
    Tendsto (fun N => finiteCoefficientTest N p) atTop (𝓝 (schurAglerNorm p)) := by
  rw [schurAglerNorm_eq_iSup_finiteCoefficientTest]
  exact tendsto_atTop_iSup (finiteCoefficientTest_monotone p)

/-- At each fixed nonzero radius below one, the increasingly fine spectral
grids converge to the full Schur–Agler norm on every quadratic. -/
theorem spectralGridNorm_tendsto (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun N => spectralGridNorm (N+1) r p) atTop (𝓝 (schurAglerNorm p)) := by
  let η (N : ℕ) : ℝ := 256*((N+1 : ℕ) : ℝ)^4*r^(N+1)
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 4 hr₀.le hr₁
    have ha := h.comp (tendsto_add_atTop_nat 1)
    simpa only [η, mul_assoc, mul_zero] using ha.const_mul (256 : ℝ)
  have hf : Tendsto (fun N => ENNReal.ofReal (Real.sqrt (1-η N))) atTop (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (Real.sqrt (1-0))).comp
      (Real.continuous_sqrt.tendsto (1-0) |>.comp (tendsto_const_nhds.sub hη))
  have hmul := ENNReal.Tendsto.mul hf (Or.inl one_ne_zero) (finiteCoefficientTest_tendsto p)
    (Or.inr ENNReal.one_ne_top)
  refine Filter.Tendsto.squeeze' (by simpa using hmul)
    (tendsto_const_nhds (x := schurAglerNorm p)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hη.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
      N hN hN'
    exact (quantitative_spectral_grid N hN p hp r hr₀ hr₁ hN').1
  · exact Eventually.of_forall fun N => spectralGridNorm_le (N+1) r p

end Tridisk.FiniteMoments.Grid
