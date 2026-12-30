import Tridisk.Certificates.LaurentGrouping

/-! An alternative coverage check breaks large pair permutations into rows
of bounded length. -/

namespace Tridisk.Certificates.LaurentSquares

def rowIndices {n : ℕ} (l : List (Pair n)) (i : Fin n) : List (Fin n) :=
  (l.filter fun p => decide (p.1 = i)).map Prod.snd

private theorem pair_count_row {n : ℕ} (l : List (Pair n)) (i j : Fin n) :
    l.countP (fun p => decide (p = (i, j))) =
      (rowIndices l i).countP (fun q => decide (q = j)) := by
  induction l with
  | nil => simp [rowIndices]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [rowIndices, List.countP_cons, Prod.mk.injEq, beq_iff_eq, ha, hb, ih]

def sortedRow {n : ℕ} (l : List (Pair n)) (i : Fin n) : List (Fin n) :=
  (rowIndices l i).insertionSort (· ≤ ·)

def smallPermutationCheck {n : ℕ} (l r : List (Pair n)) : Bool :=
  (List.finRange n).all fun i => sortedRow l i == sortedRow r i

theorem smallPermutationCheck_sound {n : ℕ} {l r : List (Pair n)}
    (h : smallPermutationCheck l r = true) : l.Perm r := by
  apply List.perm_iff_count.mpr
  rintro ⟨i,j⟩
  simp only [List.count_eq_countP, Bool.beq_eq_decide_eq]
  rw [pair_count_row, pair_count_row]
  have he := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  have h₁ : (sortedRow l i).Perm (rowIndices l i) := List.perm_insertionSort _ _
  have h₂ : (sortedRow r i).Perm (rowIndices r i) := List.perm_insertionSort _ _
  rw [he] at h₁
  exact (h₁.symm.trans h₂).countP_eq (fun q => decide (q = j))

end Tridisk.Certificates.LaurentSquares
