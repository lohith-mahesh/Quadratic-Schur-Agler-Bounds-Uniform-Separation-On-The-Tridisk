import Tridisk.Foundations.RealGramProgram
import Mathlib.Topology.Instances.Matrix

/-! The real Gram supremum is attained, including in dimension zero. -/

namespace Tridisk

open scoped Matrix ENNReal

private abbrev RealMatrix (d : ℕ) := Matrix (RealGramIndex d) (RealGramIndex d) ℝ

private theorem continuous_entry {d : ℕ} (i j : RealGramIndex d) :
    Continuous (fun K : RealMatrix d => K i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_gramForm {d : ℕ} (x : RealGramIndex d → ℝ) :
    Continuous (fun K : RealMatrix d => dotProduct (star x) (K *ᵥ x)) := by
  unfold dotProduct Matrix.mulVec
  apply continuous_finset_sum
  intro i _
  apply continuous_const.mul
  apply continuous_finset_sum
  intro j _
  exact (continuous_entry i j).mul continuous_const

/-- The feasible set is closed: symmetry, the tested quadratic forms, and the
diagonal inequalities are all closed constraints in the matrix entries. -/
theorem isClosed_quadraticGrams (d : ℕ) : IsClosed {K : RealMatrix d | IsQuadraticGram K} := by
  let s : Set (RealMatrix d) :=
    ⋂ i, ⋂ j, {K | K j i = K i j}
  let t : Set (RealMatrix d) :=
    ⋂ x : RealGramIndex d → ℝ, {K | 0 ≤ dotProduct (star x) (K *ᵥ x)}
  let u : Set (RealMatrix d) :=
    ⋂ i : Fin d, {K | K (.inl i) (.inl i) + K (.inr i) (.inr i) ≤ 1}
  have hs : IsClosed s := isClosed_iInter (fun i =>
    isClosed_iInter (fun j => isClosed_eq (continuous_entry j i) (continuous_entry i j)))
  have ht : IsClosed t := isClosed_iInter (fun x => isClosed_le continuous_const (continuous_gramForm x))
  have hu : IsClosed u := isClosed_iInter (fun i =>
    isClosed_le ((continuous_entry (.inl i) (.inl i)).add (continuous_entry (.inr i) (.inr i)))
      continuous_const)
  have heq : {K : RealMatrix d | IsQuadraticGram K} = (s ∩ t) ∩ u := by
    ext K
    simp only [s, t, u, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, IsQuadraticGram,
      Matrix.PosSemidef, Matrix.IsHermitian, Matrix.ext_iff, Matrix.conjTranspose_apply, star_trivial]
    have hc : Kᴴ = fun i j => K j i := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hc]
  rw [heq]
  exact (hs.inter ht).inter hu

/-- Every feasible real Gram lies in the compact coordinate box with entries
between minus one and one. -/
theorem isCompact_quadraticGrams (d : ℕ) : IsCompact {K : RealMatrix d | IsQuadraticGram K} := by
  let box : Set (RealMatrix d) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1))
  have hbox : IsCompact box := isCompact_univ_pi (fun _ =>
    isCompact_univ_pi (fun _ => isCompact_Icc))
  refine hbox.of_isClosed_subset (isClosed_quadraticGrams d) ?_
  intro K hK
  obtain ⟨u, rfl⟩ := exists_realGram_of_posSemidef hK.1
  have hu i := (realGram_diagonal u i).symm.trans_le (hK.2 i)
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies]
  intro i _ j _
  exact abs_le.mp (realGram_abs_le_one u hu i j)

private theorem continuous_realGramScore {d : ℕ} (A : Fin d → Fin d → ℂ) :
    Continuous (realGramScore A) := by
  change Continuous (fun K : RealMatrix d => ∑ i, ∑ j,
    ((A i j).re * (K (.inl i) (.inl j) - K (.inr i) (.inr j)) -
      (A i j).im * (K (.inl i) (.inr j) + K (.inr i) (.inl j))))
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact (continuous_const.mul ((continuous_entry _ _).sub (continuous_entry _ _))).sub
    (continuous_const.mul ((continuous_entry _ _).add (continuous_entry _ _)))

theorem exists_quadraticGram_maximizer {d : ℕ} (A : Fin d → Fin d → ℂ) :
    ∃ K : RealMatrix d, IsQuadraticGram K ∧
      ∀ L : RealMatrix d, IsQuadraticGram L → realGramScore A L ≤ realGramScore A K := by
  have hne : {K : RealMatrix d | IsQuadraticGram K}.Nonempty := ⟨0, Matrix.PosSemidef.zero, by simp⟩
  obtain ⟨K, hK, hmax⟩ :=
    (isCompact_quadraticGrams d).exists_isMaxOn hne (continuous_realGramScore A).continuousOn
  exact ⟨K, hK, fun L hL => hmax hL⟩

theorem schurAglerNorm_realGramMaximum {d : ℕ} (A : Fin d → Fin d → ℂ) :
    ∃ K : RealMatrix d, IsQuadraticGram K ∧
      schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal (realGramScore A K) := by
  obtain ⟨K, hK, hmax⟩ := exists_quadraticGram_maximizer A
  refine ⟨K, hK, ?_⟩
  rw [schurAglerNorm_realGramProgram]
  refine le_antisymm (sSup_le ?_) (realGramScore_le_realGramNorm A K hK)
  rintro _ ⟨L, hL, rfl⟩
  exact ENNReal.ofReal_le_ofReal (hmax L hL)

end Tridisk
