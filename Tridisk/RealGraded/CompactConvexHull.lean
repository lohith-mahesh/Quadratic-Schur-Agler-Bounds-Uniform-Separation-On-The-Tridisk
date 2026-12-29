import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A compact set in finite dimension has compact convex hull. The
Carathéodory representation can always be padded to one fixed size. -/

namespace Tridisk.RealGraded

private theorem finite_convex_representation {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : s.Nonempty) {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, z i ∈ s) ∧ (∑ i, w i • z i) = x := by
  classical
  obtain ⟨ι, hι, z, w, hzs, hzi, hw₀, hw₁, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let N := Module.finrank ℝ E + 1
  have hN : Fintype.card ι ≤ N := hzi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  let e : ι ↪ Fin N := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hN)
  obtain ⟨z₀, hz₀⟩ := hs
  let W := Function.extend e w (fun _ => 0)
  let Z := Function.extend e z (fun _ => z₀)
  have hw (i : ι) : W (e i) = w i := Function.Injective.extend_apply e.injective _ _ _
  have hz (i : ι) : Z (e i) = z i := Function.Injective.extend_apply e.injective _ _ _
  have hw₀' (i : Fin N) (hi : i ∉ Set.range e) : W i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hz₀' (i : Fin N) (hi : i ∉ Set.range e) : Z i = z₀ :=
    Function.extend_apply' _ _ _ hi
  refine ⟨W, Z, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [hw]
      exact (hw₀ j).le
    · simp [hw₀' i hi]
  · calc
      (∑ i, W i) = ∑ i ∈ Finset.univ.map e, W i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        apply hw₀'
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      _ = _ := by rw [Finset.sum_map]; simpa only [hw] using hw₁
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [hz]
      exact hzs ⟨j, rfl⟩
    · rwa [hz₀' i hi]
  · calc
      (∑ i, W i • Z i) = ∑ i ∈ Finset.univ.map e, W i • Z i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have h : i ∉ Set.range e := by
          rintro ⟨j, rfl⟩
          exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        simp [hw₀' i h]
      _ = _ := by rw [Finset.sum_map]; simpa only [hw, hz] using hwz

theorem compact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  by_cases he : s.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp he, convexHull_empty]
    exact isCompact_empty
  let N := Module.finrank ℝ E + 1
  let A : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let S : Set (Fin N → E) := Set.pi Set.univ (fun _ => s)
  let f : (Fin N → ℝ) × (Fin N → E) → E := fun a => ∑ i, a.1 i • a.2 i
  have hA : IsCompact A := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hAcl : IsClosed A := by
      have h₁ : IsClosed {w : Fin N → ℝ | (∑ i, w i) = 1} :=
        isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
      have h₂ : IsClosed (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      convert h₂.inter h₁ using 1
      ext w
      simp [A]
    refine hbox.of_isClosed_subset hAcl ?_
    intro w hw
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i
    exact ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ _)⟩
  have hS : IsCompact S := isCompact_univ_pi fun _ => hs
  have hf : Continuous f := continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : f '' (A ×ˢ S) = convexHull ℝ s := by
    ext y
    constructor
    · rintro ⟨⟨w, z⟩, hz, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hz.1.1 hz.1.2
        (fun i => hz.2 i (Set.mem_univ _)) rfl
    · intro hy
      obtain ⟨w, z, hw₀, hw₁, hz, hwz⟩ := finite_convex_representation he hy
      exact ⟨(w, z), ⟨⟨hw₀, hw₁⟩, fun i _ => hz i⟩, hwz⟩
  rw [← heq]
  exact (hA.prod hS).image hf

end Tridisk.RealGraded
