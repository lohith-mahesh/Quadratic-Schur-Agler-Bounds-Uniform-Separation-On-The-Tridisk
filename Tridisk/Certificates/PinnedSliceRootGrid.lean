import Tridisk.Certificates.PinnedSliceRectangleCover

/-! The initial (190	imes25) rectangles cover the entire remaining
parameter range. The final gain column is clipped at (1/4). -/

namespace Tridisk.Certificates

private theorem exists_unit_mesh (n : ℕ) (hn : 0 < n) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ (n : ℝ)) :
    ∃ j : Fin n, (j.val : ℝ) ≤ u ∧ u ≤ (j.val : ℝ)+1 := by
  by_cases h : u < (n : ℝ)
  · refine ⟨⟨⌊u⌋₊,(Nat.floor_lt hu).2 h⟩,Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩
  · let j : Fin n := ⟨n-1,by omega⟩
    refine ⟨j,?_,?_⟩
    · have hj : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt j.isLt)
      exact hj.trans (le_of_not_gt h)
    · have hj : (j.val : ℝ)+1=(n : ℝ) := by
        change ((n-1 : ℕ) : ℝ)+1=(n : ℝ)
        rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
      exact hu'.trans_eq hj.symm

/-- Initial box with width (1/1000) in the square coefficient and
(1/2000) in the gain. -/
def pinnedSliceRootRectangle (i : Fin 190) (j : Fin 25) : PinnedSliceRectangle where
  aLo := (i.val : ℚ)/1000
  aHi := ((i.val : ℚ)+1)/1000
  mLo := 11899/50000+(j.val : ℚ)/2000
  mHi := min (1/4) (11899/50000+((j.val : ℚ)+1)/2000)

/-- Every admissible pair in the two-dimensional calculation belongs to
an initial rectangle, including endpoints shared by adjacent cells. -/
theorem exists_pinnedSliceRootRectangle (a m : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 19/100)
    (hm : 11899/50000 ≤ m) (hm' : m ≤ 1/4) :
    ∃ i : Fin 190, ∃ j : Fin 25, (pinnedSliceRootRectangle i j).Contains a m := by
  obtain ⟨i,hi₀,hi₁⟩ := exists_unit_mesh 190 (by decide) (1000*a)
    (by linarith only [ha]) (by norm_num; linarith only [ha'])
  obtain ⟨j,hj₀,hj₁⟩ := exists_unit_mesh 25 (by decide) (2000*(m-11899/50000))
    (by linarith only [hm]) (by norm_num; linarith only [hm'])
  refine ⟨i,j,?_⟩
  simp only [PinnedSliceRectangle.Contains,pinnedSliceRootRectangle,
    Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Rat.cast_min]
  exact ⟨by linarith only [hi₀],by linarith only [hi₁],by linarith only [hj₀],
    le_min hm' (by linarith only [hj₁])⟩

/-- Direct application of the checked rectangle forest to all root
parameters. Only the soundness of the supplied numerical checks is used. -/
theorem pinnedSliceRootForest_sound (g : ℚ) (checkCap : ℚ → ℚ → Bool)
    (checkLeaf : PinnedSliceRectangle → ℕ → Bool)
    (admissible good : ℝ → ℝ → Prop)
    (capSound : ∀ a₀ cap : ℚ, checkCap a₀ cap = true →
      ∀ a m : ℝ, (a₀ : ℝ) ≤ a → admissible a m → m ≤ (cap : ℝ))
    (leafSound : ∀ R i, checkLeaf R i = true →
      ∀ a m : ℝ, R.Contains a m → (g : ℝ) < m → admissible a m → good a m)
    (forest : Fin 190 → Fin 25 → PinnedSliceRectangleTree)
    (h : ∀ i j, (forest i j).check g checkCap checkLeaf (pinnedSliceRootRectangle i j) = true)
    (a m : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 19/100)
    (hm : 11899/50000 ≤ m) (hm' : m ≤ 1/4) (hg : (g : ℝ)<m)
    (had : admissible a m) : good a m := by
  obtain ⟨i,j,hcontains⟩ := exists_pinnedSliceRootRectangle a m ha ha' hm hm'
  exact PinnedSliceRectangleTree.check_sound g checkCap checkLeaf admissible good capSound
    leafSound (forest i j) (pinnedSliceRootRectangle i j) (h i j) a m hcontains hg had

end Tridisk.Certificates
