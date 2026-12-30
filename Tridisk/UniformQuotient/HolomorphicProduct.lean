import Tridisk.UniformQuotient.PolynomialApproximation

/-! # Multiplicativity of the strict Taylor calculus on bounded holomorphic functions -/

open Filter Set
open scoped Topology

namespace Tridisk.UniformQuotient

open FiniteMoments
noncomputable section

variable {d : ℕ}

/-- Pointwise multiplication of two bounded holomorphic functions. -/
def holomorphicProduct (f g : BoundedHolomorphic d) : BoundedHolomorphic d :=
  ⟨f.val * g.val,
    ⟨⟨fun z ↦ f.representative z * g.representative z, f.representative.analytic.mul g.representative.analytic⟩,
      fun z ↦ by
        change f.val z * g.val z = f.representative z * g.representative z
        rw [f.representative_eq z, g.representative_eq z]⟩⟩

@[simp] theorem holomorphicProduct_apply (f g : BoundedHolomorphic d) (z : OpenPolydisk d) :
    (holomorphicProduct f g).val z = f.val z * g.val z :=
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem tendsto_of_norm_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {u : ℕ → Y} {p : Y} {b : ℕ → ℝ}
    (hlim : Tendsto b atTop (𝓝 0)) (hbound : ∀ n, ‖u n - p‖ ≤ b n) :
    Tendsto u atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  simpa only [dist_eq_norm] using (hbound n).trans_lt hn

/-- Strict evaluation is multiplicative, by approximation on a fixed compact polydisk. -/
theorem strictEvaluation_holomorphicProduct (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) (f g : BoundedHolomorphic d) :
    strictEvaluation T hT (holomorphicProduct f g) =
      strictEvaluation T hT f * strictEvaluation T hT g := by
  let A := strictEvaluation T hT
  obtain ⟨s, K, hs, hs', hK, hlocal⟩ := exists_strictEvaluation_diff_bound T hT
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hε (n : ℕ) : 0 < ε n := pow_pos (by norm_num) _
  have hε_le (n : ℕ) : ε n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let p (n : ℕ) := (exists_polynomial_approx_on_radius f.representative hs hs' (hε n)).choose
  let q (n : ℕ) := (exists_polynomial_approx_on_radius g.representative hs hs' (hε n)).choose
  have hp (n : ℕ) (z : OpenPolydisk d) (hz : ∀ i, ‖z.val i‖ ≤ s) :
      ‖(boundedPolynomial (p n)).val z - f.val z‖ ≤ ε n := by
    rw [boundedPolynomial_apply, ← f.representative_eq z]
    exact (exists_polynomial_approx_on_radius f.representative hs hs' (hε n)).choose_spec z hz
  have hq (n : ℕ) (z : OpenPolydisk d) (hz : ∀ i, ‖z.val i‖ ≤ s) :
      ‖(boundedPolynomial (q n)).val z - g.val z‖ ≤ ε n := by
    rw [boundedPolynomial_apply, ← g.representative_eq z]
    exact (exists_polynomial_approx_on_radius g.representative hs hs' (hε n)).choose_spec z hz
  have hlim : Tendsto (fun n ↦ K * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul K
  have hp_lim : Tendsto (fun n ↦ A (boundedPolynomial (p n))) atTop (𝓝 (A f)) :=
    tendsto_of_norm_sub_le hlim (fun n ↦ hlocal _ _ (hε n).le (fun z hz ↦ hp n z hz))
  have hq_lim : Tendsto (fun n ↦ A (boundedPolynomial (q n))) atTop (𝓝 (A g)) :=
    tendsto_of_norm_sub_le hlim (fun n ↦ hlocal _ _ (hε n).le (fun z hz ↦ hq n z hz))
  let B : ℝ := ‖g‖ + 1 + ‖f‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hproduct (n : ℕ) (z : OpenPolydisk d) (hz : ∀ i, ‖z.val i‖ ≤ s) :
      ‖(boundedPolynomial (p n * q n)).val z - (holomorphicProduct f g).val z‖ ≤ B * ε n := by
    let u := MvPolynomial.eval z.val (p n)
    let v := MvPolynomial.eval z.val (q n)
    have hPu : ‖u - f.val z‖ ≤ ε n := hp n z hz
    have hQv : ‖v - g.val z‖ ≤ ε n := hq n z hz
    have hv : ‖v‖ ≤ ‖g‖ + 1 := by
      have he : v = (v - g.val z) + g.val z := by abel
      calc
        ‖v‖ ≤ ‖v - g.val z‖ + ‖g.val z‖ := by simpa only [← he] using norm_add_le (v - g.val z) (g.val z)
        _ ≤ ‖g‖ + 1 := by
          have hg : ‖g.val z‖ ≤ ‖g‖ := g.val.norm_coe_le_norm z
          exact (add_le_add (hQv.trans (hε_le n)) hg).trans_eq (add_comm _ _)
    rw [boundedPolynomial_apply, holomorphicProduct_apply, map_mul]
    change ‖u * v - f.val z * g.val z‖ ≤ B * ε n
    rw [show u * v - f.val z * g.val z = (u - f.val z) * v + f.val z * (v - g.val z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ε n * (‖g‖ + 1) + ‖f‖ * ε n := by
        exact add_le_add (mul_le_mul hPu hv (norm_nonneg _) (hε n).le)
          (mul_le_mul (f.val.norm_coe_le_norm z) hQv (norm_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp [B]; ring
  have hproduct_lim : Tendsto (fun n ↦ A (boundedPolynomial (p n * q n))) atTop
      (𝓝 (A (holomorphicProduct f g))) :=
    tendsto_of_norm_sub_le (by simpa only [mul_zero] using (hε_lim.const_mul B).const_mul K)
      (fun n ↦ hlocal _ _ (mul_nonneg hB (hε n).le) (fun z hz ↦ hproduct n z hz))
  have hmulEval (n : ℕ) :
      A (boundedPolynomial (p n * q n)) = A (boundedPolynomial (p n)) * A (boundedPolynomial (q n)) := by
    simp only [A, strictEvaluation_apply, evaluate_boundedPolynomial, ← evaluationHom_eq_evaluate, map_mul]
  exact tendsto_nhds_unique hproduct_lim (by simpa only [hmulEval] using hp_lim.mul hq_lim)

end
end Tridisk.UniformQuotient

