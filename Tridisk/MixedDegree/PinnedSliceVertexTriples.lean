import Tridisk.MixedDegree.PinnedSlicePerimeter

/-! Reduce an antipodal vertex set to ordered triples of its chosen representatives. -/

namespace Tridisk.MixedDegree

open MeasureTheory

private theorem ordered_three {n : ℕ} (a b c : Fin n) :
    ∃ i j k : Fin n, i ≤ j ∧ j ≤ k ∧
      (a=i ∨ a=j ∨ a=k) ∧ (b=i ∨ b=j ∨ b=k) ∧ (c=i ∨ c=j ∨ c=k) := by
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact ⟨a,b,c,hab,hbc,Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
    · rcases le_total a c with hac|hca
      · exact ⟨a,c,b,hac,hcb,Or.inl rfl,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩
      · exact ⟨c,a,b,hca,hab,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),Or.inl rfl⟩
  · rcases le_total a c with hac|hca
    · exact ⟨b,a,c,hba,hac,Or.inr (Or.inl rfl),Or.inl rfl,Or.inr (Or.inr rfl)⟩
    · rcases le_total b c with hbc|hcb
      · exact ⟨b,c,a,hbc,hca,Or.inr (Or.inr rfl),Or.inl rfl,Or.inr (Or.inl rfl)⟩
      · exact ⟨c,b,a,hcb,hba,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl),Or.inl rfl⟩

/-- A cap on all ordered triples of a list of representatives controls the
sum of the lengths of the generators when the sign sums lie in the convex
hull of those representatives and their antipodes. -/
theorem sum_norm_le_half_of_ordered_vertex_chords {n : ℕ}
    (v : Fin 3 → ℂ) (W : Fin n → ℂ) (M : ℝ)
    (hW : ∀ s : Fin 3 → ℝ, (∀ j, s j=1 ∨ s j= -1) →
      (∑ j, s j • v j) ∈ convexHull ℝ (Set.range W ∪ Set.range (fun i => -W i)))
    (hcap : ∀ i j k : Fin n, i ≤ j → j ≤ k →
      ‖W i-W j‖+‖W j-W k‖+‖W k+W i‖ ≤ M) :
    (∑ j, ‖v j‖) ≤ M/2 := by
  apply sum_norm_le_half_of_signedSums_mem_convexHull v _ M hW
  intro P hP
  have hh (i : Fin 3) : ∃ j, P i=W j ∨ P i= -W j := by
    rcases hP i with hp|hp
    · obtain ⟨j,hj⟩ := hp
      exact ⟨j,Or.inl hj.symm⟩
    · obtain ⟨j,hj⟩ := hp
      exact ⟨j,Or.inr hj.symm⟩
  classical
  choose f hf using hh
  obtain ⟨i,j,k,hij,hjk,ha,hb,hc⟩ := ordered_three (f 0) (f 1) (f 2)
  let R : Fin 3 → ℂ := ![W i,W j,W k]
  have hmaps (l : Fin 3) : ∃ m : Fin 3, P l=R m ∨ P l= -R m := by
    have he : f l=i ∨ f l=j ∨ f l=k := by
      fin_cases l
      · exact ha
      · exact hb
      · exact hc
    rcases he with e|e|e
    · refine ⟨0,?_⟩
      simpa [R,e] using hf l
    · refine ⟨1,?_⟩
      simpa [R,e] using hf l
    · refine ⟨2,?_⟩
      simpa [R,e] using hf l
  have hMono := pinnedSliceIntegratedSupport_mono_of_antipodal_inclusion P R hmaps
  exact hMono.trans <| (pinnedSliceIntegratedSupport_le_cyclic_chords R).trans (hcap i j k hij hjk)

end Tridisk.MixedDegree
