import Tridisk.Foundations.Norms
import Mathlib.Analysis.Complex.AbsMax

/-! The supremum of a multivariate polynomial over the closed polydisk can be
computed on the torus, by applying maximum modulus to its coordinate slices. -/

namespace Tridisk

private theorem differentiable_eval_update {d : ℕ} (p : Polynomial d)
    (z : Fin d → ℂ) (i : Fin d) :
    Differentiable ℂ (fun ζ : ℂ => MvPolynomial.eval (Function.update z i ζ) p) := by
  classical
  simp only [MvPolynomial.eval_eq']
  apply Differentiable.sum
  intro m _
  refine (differentiable_const _).mul ?_
  apply Differentiable.finset_prod
  intro j _
  apply Differentiable.pow
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact differentiable_id
  · simp only [Function.update_of_ne h]
    exact differentiable_const _

/-- Move one coordinate to the boundary without decreasing the modulus. -/
theorem exists_boundary_update {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (i : Fin d) (hi : ‖z i‖ ≤ 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ‖MvPolynomial.eval z p‖ ≤ ‖MvPolynomial.eval (Function.update z i ζ) p‖ := by
  let f : ℂ → ℂ := fun ζ => MvPolynomial.eval (Function.update z i ζ) p
  have hb : Bornology.IsBounded (Metric.ball (0 : ℂ) 1) := Metric.isBounded_ball
  have hn : (Metric.ball (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨ζ, hζ, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hn
    (differentiable_eval_update p z i).diffContOnCl
  have hζ' : ‖ζ‖ = 1 := by
    have h := Metric.frontier_ball_subset_sphere hζ
    simpa only [Metric.mem_sphere, dist_zero_right] using h
  have hz' : z i ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hi
  refine ⟨ζ, hζ', ?_⟩
  simpa [f, Function.comp_apply, Function.update_eq_self] using hmax hz'

/-- A torus point dominates every prescribed point of the closed polydisk. -/
theorem exists_torus_eval_norm_ge {d : ℕ} (p : Polynomial d) (z : ClosedPolydisk d) :
    ∃ w : Torus d, ‖MvPolynomial.eval z.val p‖ ≤ ‖MvPolynomial.eval w.val p‖ := by
  classical
  have hfill : ∀ s : Finset (Fin d), ∃ w : ClosedPolydisk d,
      (∀ j ∈ s, ‖w.val j‖ = 1) ∧
        ‖MvPolynomial.eval z.val p‖ ≤ ‖MvPolynomial.eval w.val p‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨z, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w, hw, hzw⟩ := ih
      obtain ⟨ζ, hζ, hζw⟩ := exists_boundary_update p w.val i (w.property i)
      have hcl : Function.update w.val i ζ ∈ ClosedPolydisk d := by
        intro j
        by_cases h : j = i
        · subst j
          simpa only [Function.update_self, hζ] using (le_rfl : (1 : ℝ) ≤ 1)
        · simpa only [Function.update_of_ne h] using w.property j
      refine ⟨⟨Function.update w.val i ζ, hcl⟩, ?_, hzw.trans hζw⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        simpa only [Function.update_self] using hζ
      · have hji : j ≠ i := fun hji => hi (hji ▸ h)
        simpa only [Function.update_of_ne hji] using hw j h
  obtain ⟨w, hw, hzw⟩ := hfill Finset.univ
  exact ⟨⟨w.val, fun j => hw j (Finset.mem_univ j)⟩, hzw⟩

theorem polydiskNorm_eq_torusNorm {d : ℕ} (p : Polynomial d) :
    polydiskNorm p = torusNorm p := by
  apply le_antisymm _ (torusNorm_le_polydiskNorm p)
  refine iSup_le fun z => ?_
  obtain ⟨w, hzw⟩ := exists_torus_eval_norm_ge p z
  exact (ENNReal.ofReal_le_ofReal hzw).trans
    (le_iSup (fun w : Torus d => ENNReal.ofReal ‖MvPolynomial.eval w.val p‖) w)

/-- Scalar polynomial evaluation is continuous in all coordinates. -/
theorem continuous_scalar_eval {d : ℕ} (p : Polynomial d) :
    Continuous (fun z : Fin d → ℂ => MvPolynomial.eval z p) := by
  classical
  simp only [MvPolynomial.eval_eq']
  apply continuous_finset_sum
  intro m _
  refine continuous_const.mul ?_
  apply continuous_finset_prod
  intro j _
  exact (continuous_apply j).pow (m j)

/-- The scalar norm is realized at a point of the torus. -/
theorem exists_torus_norming_point {d : ℕ} (p : Polynomial d) :
    ∃ w : Torus d, torusNorm p = ENNReal.ofReal ‖MvPolynomial.eval w.val p‖ := by
  have hT : IsCompact (Torus d) := by
    convert isCompact_univ_pi (fun _ : Fin d => isCompact_sphere (0 : ℂ) 1) using 1
    ext z
    simp [Torus, Metric.mem_sphere, dist_zero_right]
  have hne : (Torus d).Nonempty := ⟨fun _ => 1, fun _ => norm_one⟩
  obtain ⟨w, hw, hmax⟩ :=
    hT.exists_isMaxOn hne (continuous_scalar_eval p).norm.continuousOn
  refine ⟨⟨w, hw⟩, le_antisymm ?_ ?_⟩
  · refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
    exact hmax z.property
  · exact le_iSup (fun z : Torus d => ENNReal.ofReal ‖MvPolynomial.eval z.val p‖) ⟨w, hw⟩

open scoped ENNReal in
theorem torusNorm_lt_top {d : ℕ} (p : Polynomial d) : torusNorm p < ⊤ := by
  obtain ⟨w, hw⟩ := exists_torus_norming_point p
  rw [hw]
  exact ENNReal.ofReal_lt_top

end Tridisk
