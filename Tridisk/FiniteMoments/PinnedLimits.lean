import Tridisk.FiniteMoments.PinnedRestriction
import Tridisk.FiniteMoments.PinnedSqueezeRate
import Tridisk.Foundations.CoefficientBound
import Tridisk.Foundations.TorusCoefficientBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Quantitative convergence and finite witnesses

A secant squeeze implies an explicit uniform inverse-square estimate. A strict
operator-norm violation is witnessed on a finite-dimensional nilpotent tuple.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal Topology
open Filter

variable {d : ℕ}

/-- Every strict violation of a Schur–Agler bound on a polynomial has a
finite jointly nilpotent witness. -/
theorem exists_nilpotent_witness (p : Polynomial d) {b : ℝ≥0∞}
    (hb : b < schurAglerNorm p) :
    ∃ (N : ℕ) (G : Gram d N) (hG : IsFeasibleGram G),
      JointlyNilpotent (gramTuple hG) N ∧ b < ENNReal.ofReal ‖evaluate p (gramTuple hG)‖ := by
  obtain ⟨N, hN⟩ := exists_finiteCoefficientTest_gt p hb
  obtain ⟨G, hG, hmax, hnorm, _⟩ := nilpotent_norm_max N p
  refine ⟨N, G, hG, hilbertWord_eq_zero hG, hN.trans_le ?_⟩
  rw [hnorm]
  exact iSup_le fun A => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmax A.val A.property))

/-- A coarse degree-only estimate, sufficient for absolute uniformity on the
scalar unit sphere. Every occurring monomial has an exponent in {0,1,2} in
each coordinate. -/
theorem quadratic_norm_le_torus (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    (schurAglerNorm p).toReal ≤ (3 : ℝ)^d * (torusNorm p).toReal := by
  classical
  have hcard : p.support.card ≤ 3^d := by
    let f : p.support → Fin d → Fin 3 := fun m i =>
      ⟨m.val i, by
        have hdeg := (MvPolynomial.le_totalDegree m.property).trans hp
        rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
        have hi : m.val i ≤ ∑ j, m.val j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m.val j)) (Finset.mem_univ i)
        omega⟩
    have hf : Function.Injective f := fun m n h =>
      Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf
  have hL := ENNReal.toReal_mono (b := ENNReal.ofReal (∑ m ∈ p.support, ‖p.coeff m‖))
    ENNReal.ofReal_ne_top (schurAglerNorm_le_coefficientSum p)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hL
  exact hL.trans <| calc
    _ ≤ ∑ _ ∈ p.support, (torusNorm p).toReal :=
      Finset.sum_le_sum fun m _ => coefficient_norm_le_torusNorm_toReal p m
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      exact_mod_cast hcard

theorem pinnedError_of_squeeze {N : ℕ} (hN : 3 ≤ N) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2)
    (hsqueeze : pinnedNorm N p ≤ ENNReal.ofReal ((Real.cos (Real.pi / N))⁻¹) *
      finiteCoefficientTest (N - 1) p) :
    0 ≤ (pinnedNorm N p).toReal - (schurAglerNorm p).toReal ∧
    (pinnedNorm N p).toReal - (schurAglerNorm p).toReal ≤
      (Real.pi / N)^2 * (schurAglerNorm p).toReal :=
  pinnedSqueeze_relative_error hN (finiteCoefficientTest_le _ _)
    (schurAglerNorm_le_pinnedNorm p (hp.trans (by omega))) (schurAglerNorm_lt_top p) hsqueeze

theorem pinnedUniformError_of_squeeze {N : ℕ} (hN : 3 ≤ N) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) (hn : torusNorm p = 1)
    (hsqueeze : pinnedNorm N p ≤ ENNReal.ofReal ((Real.cos (Real.pi / N))⁻¹) *
      finiteCoefficientTest (N - 1) p) :
    |(pinnedNorm N p).toReal - (schurAglerNorm p).toReal| ≤
      (3 : ℝ)^d * (Real.pi / N)^2 := by
  obtain ⟨hL, hU⟩ := pinnedError_of_squeeze hN p hp hsqueeze
  rw [abs_of_nonneg hL]
  refine hU.trans ?_
  rw [mul_comm ((3 : ℝ)^d)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa [hn] using quadratic_norm_le_torus p hp

/-- The inverse-square estimate also gives uniform convergence as a filter
statement on the scalar unit sphere of the quadratic coefficient space. -/
theorem pinnedUniformTendsto_of_squeeze
    (hsqueeze : ∀ (N : ℕ), 3 ≤ N → ∀ (p : Polynomial d), p.totalDegree ≤ 2 →
      pinnedNorm N p ≤ ENNReal.ofReal ((Real.cos (Real.pi / N))⁻¹) *
        finiteCoefficientTest (N - 1) p) :
    TendstoUniformlyOn (fun N (p : Polynomial d) => (pinnedNorm N p).toReal)
      (fun p => (schurAglerNorm p).toReal) atTop
      {p | p.totalDegree ≤ 2 ∧ torusNorm p = 1} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun N : ℕ => (3 : ℝ)^d * (Real.pi / N)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat Real.pi).pow 2).const_mul ((3 : ℝ)^d)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (3 : ℕ)]
    with N hN h3 p hp
  rw [Real.dist_eq, abs_sub_comm]
  exact (pinnedUniformError_of_squeeze h3 p hp.1 hp.2 (hsqueeze N h3 p hp.1)).trans_lt hN

end Tridisk.FiniteMoments
