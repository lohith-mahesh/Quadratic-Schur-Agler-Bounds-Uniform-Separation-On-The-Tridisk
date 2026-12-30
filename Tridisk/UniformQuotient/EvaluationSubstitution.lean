import Tridisk.UniformQuotient.HolomorphicProduct
import Tridisk.UniformQuotient.PolydiskPullback

/-! # Strict evaluation commutes with coordinate substitution

Once the pulled back coordinate functions are evaluated, continuity on smaller
polydisks extends polynomial substitution to all bounded holomorphic functions.
-/

open Filter Set Metric
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d e : ℕ}

private theorem boundedPolynomial_add (p q : Polynomial e) :
    boundedPolynomial (p + q) = boundedPolynomial p + boundedPolynomial q := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext (fun z ↦ by simp [BoundedContinuousFunction.add_apply])

private theorem boundedPolynomial_mul (p q : Polynomial e) :
    boundedPolynomial (p * q) = holomorphicProduct (boundedPolynomial p) (boundedPolynomial q) := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext (fun z ↦ by simp)

private theorem pullback_polynomial_constant (u : PolydiskMap d e) (c : ℂ) :
    u.pullback (boundedPolynomial (MvPolynomial.C c)) = boundedPolynomial (MvPolynomial.C c) := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext (fun z ↦ by simp)

private theorem pullback_product (u : PolydiskMap d e) (f g : BoundedHolomorphic e) :
    u.pullback (holomorphicProduct f g) = holomorphicProduct (u.pullback f) (u.pullback g) := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext (fun z ↦ by simp)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem strictEvaluation_pullback_polynomial (u : PolydiskMap d e) (T : ContractionTuple d E)
    (S : ContractionTuple e E) (hT : ∀ i, ‖T.operator i‖ < 1) (hS : ∀ i, ‖S.operator i‖ < 1)
    (hu : ∀ i, strictEvaluation T hT (u.pullback (boundedPolynomial (MvPolynomial.X i))) = S.operator i)
    (p : Polynomial e) :
    strictEvaluation T hT (u.pullback (boundedPolynomial p)) = evaluate p S := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [pullback_polynomial_constant, strictEvaluation_apply, evaluate_boundedPolynomial]
    simp only [← evaluationHom_eq_evaluate, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  | add p q hp hq =>
    rw [boundedPolynomial_add, map_add, map_add, hp, hq]
    simp only [← evaluationHom_eq_evaluate, map_add]
  | mul_X p i hp =>
    rw [boundedPolynomial_mul, pullback_product, strictEvaluation_holomorphicProduct, hp, hu i]
    simp only [← evaluationHom_eq_evaluate, map_mul, evaluationHom_X]

/-- Substitution holds for bounded holomorphic functions, provided the images of the
coordinate functions are the entries of the second strict contraction tuple. -/
theorem strictEvaluation_pullback (u : PolydiskMap d e) (T : ContractionTuple d E)
    (S : ContractionTuple e E) (hT : ∀ i, ‖T.operator i‖ < 1) (hS : ∀ i, ‖S.operator i‖ < 1)
    (hu : ∀ i, strictEvaluation T hT (u.pullback (boundedPolynomial (MvPolynomial.X i))) = S.operator i)
    (f : BoundedHolomorphic e) :
    strictEvaluation T hT (u.pullback f) = strictEvaluation S hS f := by
  obtain ⟨s, K, hs, hs', hK, hlocal⟩ := exists_strictEvaluation_diff_bound T hT
  obtain ⟨t, L, ht, ht', hL, hlocalS⟩ := exists_strictEvaluation_diff_bound S hS
  let D : Set (Coordinates d) := closedBall 0 s
  have hD : D ⊆ OpenPolydisk d := fun z hz i ↦
    (norm_le_pi_norm z i).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt hs')
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : Coordinates d) s).exists_isMaxOn
    ⟨0, mem_closedBall_self hs.le⟩ (u.analytic.continuousOn.mono hD).norm
  have hw' : ‖u.toFun w‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (u.mapsTo (hD hw))
  let ρ := max t ((1 + ‖u.toFun w‖) / 2)
  have hρ : 0 < ρ := ht.trans_le (le_max_left _ _)
  have hρ' : ρ < 1 := max_lt ht' (by linarith)
  have hρu (z : OpenPolydisk d) (hz : ∀ i, ‖z.val i‖ ≤ s) (i : Fin e) :
      ‖(u.mapOpen z).val i‖ ≤ ρ := by
    have hzD : z.val ∈ D := mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hs.le).mpr hz)
    exact (norm_le_pi_norm _ i).trans ((hmax hzD).trans
      (le_trans (by linarith) (le_max_right _ _)))
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let p (n : ℕ) := (exists_polynomial_approx_on_radius f.representative hρ hρ' (hε n)).choose
  have hp (n : ℕ) (z : OpenPolydisk e) (hz : ∀ i, ‖z.val i‖ ≤ ρ) :
      ‖(boundedPolynomial (p n)).val z - f.val z‖ ≤ ε n := by
    rw [boundedPolynomial_apply, ← f.representative_eq z]
    exact (exists_polynomial_approx_on_radius f.representative hρ hρ' (hε n)).choose_spec z hz
  have hlimT : Tendsto (fun n ↦ strictEvaluation T hT (u.pullback (boundedPolynomial (p n)))) atTop
      (𝓝 (strictEvaluation T hT (u.pullback f))) := by
    refine Metric.tendsto_nhds.mpr (fun a ha ↦ ?_)
    have hl : Tendsto (fun n ↦ K * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε_lim.const_mul K
    filter_upwards [hl.eventually (gt_mem_nhds ha)] with n hn
    rw [dist_eq_norm]
    exact (hlocal _ _ (hε n).le (fun z hz ↦ by
      simp only [PolydiskMap.pullback_apply]
      exact hp n _ (hρu z hz))).trans_lt hn
  have hlimS : Tendsto (fun n ↦ strictEvaluation S hS (boundedPolynomial (p n))) atTop
      (𝓝 (strictEvaluation S hS f)) := by
    refine Metric.tendsto_nhds.mpr (fun a ha ↦ ?_)
    have hl : Tendsto (fun n ↦ L * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε_lim.const_mul L
    filter_upwards [hl.eventually (gt_mem_nhds ha)] with n hn
    rw [dist_eq_norm]
    exact (hlocalS _ _ (hε n).le (fun z hz ↦ hp n z
      (fun i ↦ (hz i).trans (le_max_left _ _)))).trans_lt hn
  exact tendsto_nhds_unique (by
    simpa only [strictEvaluation_pullback_polynomial u T S hT hS hu] using hlimT)
    (by simpa only [strictEvaluation_apply, evaluate_boundedPolynomial] using hlimS)

end
end Tridisk.UniformQuotient

