import Tridisk.Certificates.PinnedSliceVerifiedPolygon

/-! Memory-bounded joining of the same exact polygon checks. Long closed
computations are split into short vertex-row ranges before kernel replay. -/

namespace Tridisk.Certificates.PinnedPolygonReplay

def tableSizeCheck (R : PinnedPolygonReplay) (n : ℕ) : Bool :=
  decide (n ≤ R.lattice.size) &&
    (List.finRange n).all (fun i =>
      decide (n ≤ (R.minus.getD i #[]).size ∧ n ≤ (R.plus.getD i #[]).size))

def distanceRowCheck (R : PinnedPolygonReplay) (i : ℕ) : Bool :=
  let a := R.lattice.getD i (0,0)
  let dm := (R.minus.getD i #[]).toList
  let dp := (R.plus.getD i #[]).toList
  (R.lattice.toList.zip (dm.zip dp)).all fun (b,d,s) =>
    decide (((a.1-b.1)^2+(a.2-b.2)^2 : ℤ).toNat ≤ d^2) &&
    decide (((a.1+b.1)^2+(a.2+b.2)^2 : ℤ).toNat ≤ s^2)

def tripleRowCheck (R : PinnedPolygonReplay) (n i : ℕ) : Bool :=
  (List.range (n-i)).all fun δ =>
    let j := i+δ
    let dij := (R.minus.getD i #[]).getD j 0
    let dm := (R.minus.getD j #[]).toList.drop j
    let dp := (R.plus.getD i #[]).toList.drop j
    (dm.zip dp).all fun (d,p) => decide (dij+d+p+9 ≤ R.cap)

def rowBlockCheck (check : ℕ → Bool) (start width : ℕ) : Bool :=
  (List.range width).all fun j => check (start+j)

theorem rowBlockCheck_sound {check : ℕ → Bool} {start width : ℕ}
    (h : rowBlockCheck check start width = true)
    {i : ℕ} (hlo : start ≤ i) (hhi : i < start+width) : check i = true := by
  have hj : i-start ∈ List.range width := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le hlo] using List.all_eq_true.mp h _ hj

/-- A collection of exact distance-row checks implies the original distance
checker, so the mathematical certificate has not changed. -/
theorem distancesCheck_of_rows (R : PinnedPolygonReplay) (P : PinnedPolygon)
    (hs : R.tableSizeCheck ((P.count+1)+(P.count+1)) = true)
    (h : ∀ i < (P.count+1)+(P.count+1), R.distanceRowCheck i = true) :
    R.distancesCheck P = true := by
  let n := (P.count+1)+(P.count+1)
  change (R.tableSizeCheck n && (List.finRange n).all
    (fun i => R.distanceRowCheck i)) = true
  exact Bool.and_eq_true_iff.mpr
    ⟨hs,List.all_eq_true.mpr (fun i _ => h i i.isLt)⟩

/-- A collection of exact triple-row checks implies the original triple
checker without reducing the entire three-index verification at once. -/
theorem triplesCheck_of_rows (R : PinnedPolygonReplay) (P : PinnedPolygon)
    (hs : R.tableSizeCheck ((P.count+1)+(P.count+1)) = true)
    (h : ∀ i < (P.count+1)+(P.count+1), R.tripleRowCheck ((P.count+1)+(P.count+1)) i = true) :
    R.triplesCheck P = true := by
  let n := (P.count+1)+(P.count+1)
  change (R.tableSizeCheck n && (List.finRange n).all
    (fun i => R.tripleRowCheck n i)) = true
  exact Bool.and_eq_true_iff.mpr
    ⟨hs,List.all_eq_true.mpr (fun i _ => h i i.isLt)⟩

end Tridisk.Certificates.PinnedPolygonReplay
