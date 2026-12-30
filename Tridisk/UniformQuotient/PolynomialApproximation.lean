import Tridisk.UniformQuotient.PolynomialCompatibility
import Tridisk.FiniteMoments.HolomorphicNormComparison
import Tridisk.UniformQuotient.StrictEvaluation

/-! Polynomial approximation on smaller closed polydisks and its evaluation stability. -/

open Filter Set
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

/-- Taylor cutoffs approximate any holomorphic function uniformly on each smaller
closed polydisk. The polynomial is evaluated at the original coordinates. -/
theorem exists_polynomial_approx_on_radius (f : HolomorphicPolydisk d) {s ε : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε) :
    ∃ p : Polynomial d, ∀ z : Coordinates d, (∀ i, ‖z i‖ ≤ s) →
      ‖MvPolynomial.eval z p - f z‖ ≤ ε := by
  obtain ⟨C, q, hC, hq, hq', hcoeff⟩ := radialTaylor_uniformError f hs hs'
  have hlim : Tendsto (fun N : ℕ ↦ C * q ^ N / (1 - q)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C).div_const (1 - q)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨homogeneousCutoff N (taylorBlocks f), fun z hz ↦ ?_⟩
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let w : ClosedPolydisk d := ⟨(s : ℂ)⁻¹ • z, fun i ↦ by
    change ‖(s : ℂ)⁻¹ * z i‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hz i) (inv_nonneg.mpr hs.le)).trans_eq (inv_mul_cancel₀ hs.ne')⟩
  have he : (s : ℂ) • w.val = z := by
    change (s : ℂ) • ((s : ℂ)⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hs₀, one_smul]
  have hb := hcoeff N w
  rw [he] at hb
  exact hb.trans (le_of_lt hN)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The compact scalar estimate also controls differences of bounded holomorphic evaluations. -/
theorem exists_strictEvaluation_diff_bound (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) :
    ∃ s K : ℝ, 0 < s ∧ s < 1 ∧ 0 ≤ K ∧
      ∀ (f g : BoundedHolomorphic d) {C : ℝ}, 0 ≤ C →
        (∀ z : OpenPolydisk d, (∀ i, ‖z.val i‖ ≤ s) → ‖f.val z - g.val z‖ ≤ C) →
        ‖strictEvaluation T hT f - strictEvaluation T hT g‖ ≤ K * C := by
  obtain ⟨s, K, hs, hs', hK, h⟩ := exists_strictEvaluation_local_bound T hT
  refine ⟨s, K, hs, hs', hK, fun f g C hC hfg ↦ ?_⟩
  have he := (strictEvaluation T hT).map_sub f g
  rw [← he, strictEvaluation_apply]
  refine h (f - g).representative hC (fun z hz ↦ ?_)
  let w : OpenPolydisk d := ⟨z, fun i ↦ (hz i).trans_lt hs'⟩
  change ‖(f - g).representative w‖ ≤ C
  rw [(f - g).representative_eq w]
  exact hfg w hz

end
end Tridisk.UniformQuotient

