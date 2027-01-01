import Tridisk.Certificates.PinnedSlicePolygonModel

/-! Integer reflection for the polygon check. Each distance is verified
by squaring a supplied nonnegative integer, so neither kernel evaluation of
a large square root nor trust in a numerical square-root implementation is
needed. -/

namespace Tridisk.Certificates

structure PinnedPolygonReplay where
  lattice : Array ChordLatticePoint
  minus : Array (Array ℕ)
  plus : Array (Array ℕ)
  cap : ℕ

namespace PinnedPolygonReplay

private def allFin (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f

private theorem of_allFin {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true)
    (i : Fin n) : f i = true := List.all_eq_true.mp h i (List.mem_finRange i)

private def allNat (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

private theorem of_allNat {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true)
    (i : ℕ) (hi : i < n) : f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

private def point (R : PinnedPolygonReplay) (i : ℕ) : ChordLatticePoint :=
  R.lattice.getD i (0,0)

private def dm (R : PinnedPolygonReplay) (i j : ℕ) : ℕ :=
  (R.minus.getD i #[]).getD j 0

private def dp (R : PinnedPolygonReplay) (i j : ℕ) : ℕ :=
  (R.plus.getD i #[]).getD j 0

private def differenceSquare (a b : ChordLatticePoint) : ℕ :=
  ((a.1-b.1)^2+(a.2-b.2)^2 : ℤ).toNat

private def sumSquare (a b : ChordLatticePoint) : ℕ :=
  ((a.1+b.1)^2+(a.2+b.2)^2 : ℤ).toNat

/-- The lattice agrees with exact rounding of the polygon's rational vertices. -/
def coordinatesCheck (R : PinnedPolygonReplay) (P : PinnedPolygon) (S : ℕ) : Bool :=
  allFin ((P.count+1)+(P.count+1)) fun i =>
    decide (chordRound S (P.vertex i) = R.point i)

private def rowsFit (R : PinnedPolygonReplay) (n : ℕ) : Bool :=
  decide (n ≤ R.lattice.size) &&
    allFin n fun i => decide (n ≤ (R.minus.getD i #[]).size ∧ n ≤ (R.plus.getD i #[]).size)

private theorem rowsFit_points {R : PinnedPolygonReplay} {n : ℕ}
    (h : R.rowsFit n = true) : n ≤ R.lattice.size :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem rowsFit_rows {R : PinnedPolygonReplay} {n : ℕ}
    (h : R.rowsFit n = true) (i : Fin n) :
    n ≤ (R.minus.getD i #[]).size ∧ n ≤ (R.plus.getD i #[]).size :=
  of_decide_eq_true (of_allFin (Bool.and_eq_true_iff.mp h).2 i)

private theorem array_getD_eq_getElem {α : Type} (a : Array α) (i : ℕ) (d : α)
    (hi : i < a.size) : a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?,(Array.getElem?_eq_some_getElem_iff a i hi).2 trivial]
  rfl

/-- All listed signed distances are verified by integer squares. -/
def distancesCheck (R : PinnedPolygonReplay) (P : PinnedPolygon) : Bool :=
  let n := (P.count+1)+(P.count+1)
  R.rowsFit n && allFin n fun i =>
    let a := R.point i
    let dm := (R.minus.getD i #[]).toList
    let dp := (R.plus.getD i #[]).toList
    (R.lattice.toList.zip (dm.zip dp)).all fun (b,d,s) =>
      decide (differenceSquare a b ≤ d^2) && decide (sumSquare a b ≤ s^2)

/-- All ordered triples fit the integer perimeter cap. -/
def triplesCheck (R : PinnedPolygonReplay) (P : PinnedPolygon) : Bool :=
  let n := (P.count+1)+(P.count+1)
  R.rowsFit n && allFin n fun i => allNat (n-i) fun δ =>
    let j := (i : ℕ)+δ
    let dij := R.dm i j
    let dm := (R.minus.getD j #[]).toList.drop j
    let dp := (R.plus.getD i #[]).toList.drop j
    (dm.zip dp).all fun (d,p) => decide (dij+d+p+9 ≤ R.cap)

private theorem ceil_le_of_le_sq {z r : ℕ} (h : z ≤ r^2) : chordCeilSqrt z ≤ r := by
  unfold chordCeilSqrt
  split
  · rename_i hz
    apply Nat.succ_le_of_lt
    exact Nat.lt_of_not_ge fun hr => not_lt_of_ge
      (h.trans (Nat.pow_le_pow_left hr 2)) hz
  · exact Nat.le_of_not_gt fun hr => not_lt_of_ge
      ((Nat.sqrt_le' z).trans h) (Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0))

/-- The triangle chord bounds represented by an integer replay certificate. -/
theorem chord_sum_le (R : PinnedPolygonReplay) (P : PinnedPolygon) (S : ℕ) (hS : 0 < S)
    (hc : R.coordinatesCheck P S = true) (hd : R.distancesCheck P = true)
    (ht : R.triplesCheck P = true)
    {i j k : Fin ((P.count+1)+(P.count+1))} (hij : i ≤ j) (hjk : j ≤ k) :
    ‖chordRationalPoint (P.vertex i) - chordRationalPoint (P.vertex j)‖ +
    ‖chordRationalPoint (P.vertex j) - chordRationalPoint (P.vertex k)‖ +
    ‖chordRationalPoint (P.vertex k) + chordRationalPoint (P.vertex i)‖ ≤
      (R.cap : ℝ)/(S : ℝ) := by
  unfold coordinatesCheck at hc
  unfold distancesCheck at hd
  unfold triplesCheck at ht
  have hround (a : Fin ((P.count+1)+(P.count+1))) :
      chordRound S (P.vertex a) = R.point a := of_decide_eq_true (of_allFin hc a)
  have hdims := (Bool.and_eq_true_iff.mp hd).1
  have hDs (a b : Fin ((P.count+1)+(P.count+1))) :
      differenceSquare (R.point a) (R.point b) ≤ (R.dm a b)^2 ∧
      sumSquare (R.point a) (R.point b) ≤ (R.dp a b)^2 := by
    let dm := (R.minus.getD a #[])
    let dp := (R.plus.getD a #[])
    have ha := rowsFit_rows hdims a
    have hq := rowsFit_points hdims
    have hbm : (b : ℕ) < dm.size := b.isLt.trans_le ha.1
    have hbp : (b : ℕ) < dp.size := b.isLt.trans_le ha.2
    have hbl : (b : ℕ) < R.lattice.size := b.isLt.trans_le hq
    have hmem : (R.point b,R.dm a b,R.dp a b) ∈
        R.lattice.toList.zip (dm.toList.zip dp.toList) := by
      have hI : (b : ℕ) < (R.lattice.toList.zip (dm.toList.zip dp.toList)).length := by
        simpa only [List.length_zip,Array.length_toList,Nat.lt_min] using ⟨hbl,hbm,hbp⟩
      have h := List.getElem_mem (l := R.lattice.toList.zip (dm.toList.zip dp.toList)) hI
      rwa [List.getElem_zip,List.getElem_zip,Array.getElem_toList,
        Array.getElem_toList,Array.getElem_toList,
        ← array_getD_eq_getElem _ _ _ hbl, ← array_getD_eq_getElem _ _ _ hbm,
        ← array_getD_eq_getElem _ _ _ hbp] at h
    have h := List.all_eq_true.mp (of_allFin (Bool.and_eq_true_iff.mp hd).2 a) _ hmem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
  have hm (a b : Fin ((P.count+1)+(P.count+1))) :
      chordLatticeMinus (R.point a) (R.point b) ≤ R.dm a b+3 :=
    Nat.add_le_add_right (ceil_le_of_le_sq (hDs a b).1) 3
  have hp : chordLatticePlus (R.point k) (R.point i) ≤ R.dp i k+3 := by
    have h := (hDs i k).2
    rw [show sumSquare (R.point i) (R.point k) = sumSquare (R.point k) (R.point i) by
      unfold sumSquare; ring_nf] at h
    exact Nat.add_le_add_right (ceil_le_of_le_sq h) 3
  have h₀ : (i : ℕ) ≤ j := hij
  have h₁ : (j : ℕ) ≤ k := hjk
  have hj : (j : ℕ)-i < (P.count+1)+(P.count+1)-i := by omega
  have hT : R.dm i j + R.dm j k + R.dp i k + 9 ≤ R.cap := by
    let dm := R.minus.getD j #[]
    let dp := R.plus.getD i #[]
    have hdim := (Bool.and_eq_true_iff.mp ht).1
    have hkm : (k : ℕ) < dm.size := k.isLt.trans_le (rowsFit_rows hdim j).1
    have hkp : (k : ℕ) < dp.size := k.isLt.trans_le (rowsFit_rows hdim i).2
    have hI : (k : ℕ)-(j : ℕ) < ((dm.toList.drop j).zip (dp.toList.drop j)).length := by
      simp only [List.length_zip,List.length_drop,Array.length_toList,Nat.lt_min]
      omega
    have hmem := List.getElem_mem (l := ((dm.toList.drop j).zip (dp.toList.drop j))) hI
    simp only [List.getElem_zip,List.getElem_drop,Nat.add_sub_of_le h₁] at hmem
    rw [Array.getElem_toList,Array.getElem_toList,
      ← array_getD_eq_getElem _ _ _ hkm,← array_getD_eq_getElem _ _ _ hkp] at hmem
    have hj' := of_allNat (of_allFin (Bool.and_eq_true_iff.mp ht).2 i) ((j : ℕ)-i) hj
    simp only [Nat.add_sub_of_le h₀] at hj'
    exact of_decide_eq_true (List.all_eq_true.mp hj' _ hmem)
  have hN : chordLatticeMinus (R.point i) (R.point j) +
      chordLatticeMinus (R.point j) (R.point k) + chordLatticePlus (R.point k) (R.point i) ≤
      R.cap := by have h₁ := hm i j; have h₂ := hm j k; have h₃ := hp; omega
  have hR : (chordLatticeMinus (R.point i) (R.point j) : ℝ) +
      chordLatticeMinus (R.point j) (R.point k) + chordLatticePlus (R.point k) (R.point i) ≤
      R.cap := by exact_mod_cast hN
  have hf₁ := scaled_chord_minus_le S (P.vertex i) (P.vertex j)
  have h₂ := scaled_chord_minus_le S (P.vertex j) (P.vertex k)
  have h₃ := scaled_chord_plus_le S (P.vertex k) (P.vertex i)
  rw [hround,hround] at hf₁ h₂ h₃
  apply (le_div_iff₀ (show 0 < (S : ℝ) by exact_mod_cast hS)).mpr
  linarith only [hR,hf₁,h₂,h₃]

end PinnedPolygonReplay

end Tridisk.Certificates
