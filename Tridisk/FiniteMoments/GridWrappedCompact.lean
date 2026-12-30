import Tridisk.FiniteMoments.GridOrbit
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-! # Compact attainment in the wrapped coordinates -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

variable {m : ℕ} [NeZero m]

noncomputable def boxUnit : Box m → ℂ := Pi.single 0 1

/-- Feasible metrics in the cyclic monomial basis. -/
structure WrappedFeasible (w : ℂ) (G : Matrix (Box m) (Box m) ℂ) : Prop where
  psd : G.PosSemidef
  unit : energy G boxUnit = 1
  contractive : ∀ i x, energy G (wrap w i x) ≤ energy G x

private theorem metric_inner_mk {ι : Type} [Fintype ι] {G : Matrix ι ι ℂ}
    (hG : G.PosSemidef) (x y : ι → ℂ) :
    ⟪metricMk hG x,metricMk hG y⟫_ℂ = form G x y := rfl

private theorem wrap_single_previous (w : ℂ) (i : Fin 3) (b : Box m)
    (h : b i ≠ 0) : wrap w i (Pi.single (previous i b) 1) = Pi.single b 1 := by
  classical
  funext a
  change (if a i = 0 then w else 1) *
      (Pi.single (previous i b) 1 : Box m → ℂ) (previous i a) =
      (Pi.single b 1 : Box m → ℂ) a
  by_cases ha : a = b
  · subst a
    rw [if_neg h, one_mul, Pi.single_eq_same, Pi.single_eq_same]
  · have hp : previous i a ≠ previous i b := fun h => ha ((previous i).injective h)
    simp [Pi.single_apply, ha, hp]

theorem wrappedFeasible_diag_bound {w : ℂ} {G : Matrix (Box m) (Box m) ℂ}
    (hG : WrappedFeasible w G) (a : Box m) :
    ‖metricMk hG.psd (Pi.single a 1)‖ ≤ 1 := by
  classical
  generalize hd : total a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases h : a = 0
    · subst a
      have he : ‖metricMk hG.psd boxUnit‖^2 = 1 :=
        (metricMk_norm_sq hG.psd _).trans hG.unit
      have h := norm_nonneg (metricMk hG.psd boxUnit)
      change ‖metricMk hG.psd boxUnit‖ ≤ 1
      nlinarith
    · have hne : ∃ i, a i ≠ 0 := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i, hi⟩ := hne
      have hlt : total (previous i a) < n := by
        have h := total_previous i a hi
        omega
      apply le_trans _ (ih _ hlt _ rfl)
      rw [← wrap_single_previous w i a hi]
      apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      simpa only [← pow_two, metricMk_norm_sq] using hG.contractive i (Pi.single (previous i a) 1)

theorem wrappedFeasible_entry_bound {w : ℂ} {G : Matrix (Box m) (Box m) ℂ}
    (hG : WrappedFeasible w G) (a b : Box m) : ‖G a b‖ ≤ 1 := by
  classical
  have he : form G (Pi.single a 1) (Pi.single b 1) = G a b := by
    simp [form, ← Pi.single_star, Matrix.mulVec_single_one, single_one_dotProduct]
  rw [← he, ← metric_inner_mk hG.psd]
  exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
    (mul_le_one₀ (wrappedFeasible_diag_bound hG a) (norm_nonneg _) (wrappedFeasible_diag_bound hG b))

omit [NeZero m] in
theorem continuous_energy (x : Box m → ℂ) : Continuous (fun G => energy G x) :=
  Complex.continuous_re.comp
    (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const))

omit [NeZero m] in
private theorem isClosed_PSD : IsClosed {G : Matrix (Box m) (Box m) ℂ | G.PosSemidef} := by
  have heq : {G : Matrix (Box m) (Box m) ℂ | G.PosSemidef} =
      {G | Gᴴ = G} ∩ ⋂ x : Box m → ℂ, {G | 0 ≤ star x ⬝ᵥ G *ᵥ x} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [heq]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => ?_)
  have hz : IsClosed {z : ℂ | 0 ≤ z} := by
    simp only [Complex.nonneg_iff, Set.setOf_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  exact hz.preimage (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const))

theorem wrappedFeasible_isClosed (w : ℂ) :
    IsClosed {G : Matrix (Box m) (Box m) ℂ | WrappedFeasible w G} := by
  have heq : {G : Matrix (Box m) (Box m) ℂ | WrappedFeasible w G} =
      ({G | G.PosSemidef} ∩ {G | energy G boxUnit = 1}) ∩
      ⋂ i : Fin 3, ⋂ x : Box m → ℂ, {G | energy G (wrap w i x) ≤ energy G x} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.psd, h.unit⟩, h.contractive⟩,
      fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [heq]
  exact (isClosed_PSD.inter (isClosed_eq (continuous_energy _) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_le (continuous_energy _) (continuous_energy _))

theorem wrappedFeasible_compact (w : ℂ) :
    IsCompact {G : Matrix (Box m) (Box m) ℂ | WrappedFeasible w G} := by
  let balls : Set (Matrix (Box m) (Box m) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hb : IsCompact balls := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  refine hb.of_isClosed_subset (wrappedFeasible_isClosed w) fun G hG => ?_
  apply Set.mem_pi.mpr
  intro a _
  apply Set.mem_pi.mpr
  intro b _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact wrappedFeasible_entry_bound hG a b

theorem wrappedFeasible_nonempty (w : ℂ) (hw : ‖w‖ ≤ 1) :
    {G : Matrix (Box m) (Box m) ℂ | WrappedFeasible w G}.Nonempty := by
  classical
  have he (x : Box m → ℂ) :
      energy (1 : Matrix (Box m) (Box m) ℂ) x = ∑ b, ‖x b‖^2 := by
    rw [show (1 : Matrix (Box m) (Box m) ℂ) = diagonalMetric 1 by
      simp [diagonalMetric, diagonalWeight, Matrix.diagonal_one], diagonalMetric_energy]
    simp [diagonalWeight]
  refine ⟨1, Matrix.PosSemidef.one, ?_, fun i x => ?_⟩
  · rw [he, Finset.sum_eq_single 0]
    · simp [boxUnit]
    · intro b hb hne
      simp [boxUnit, Pi.single_apply, hne]
    · simp
  · rw [he, he, ← Fintype.sum_equiv (previous i) (fun b => ‖x (previous i b)‖^2)
      (fun b => ‖x b‖^2) (by simp)]
    refine Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    change ‖(if b i = 0 then w else 1) * x (previous i b)‖ ≤ ‖x (previous i b)‖
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    split <;> simp [hw]

theorem wrappedFeasible_attainment (w : ℂ) (hw : ‖w‖ ≤ 1) (x : Box m → ℂ) :
    ∃ G : Matrix (Box m) (Box m) ℂ, WrappedFeasible w G ∧
      ∀ H, WrappedFeasible w H → energy H x ≤ energy G x := by
  obtain ⟨G,hG,hmax⟩ := (wrappedFeasible_compact w).exists_isMaxOn
    (wrappedFeasible_nonempty w hw) (continuous_energy x).continuousOn
  exact ⟨G,hG,fun H hH => hmax hH⟩

end Tridisk.FiniteMoments.Grid
