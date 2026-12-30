import Tridisk.Certificates.LaurentGrouping

/-! Opposite Fourier frequencies share the same integer residual for these
real-coefficient squares. Mirroring saves recomputing either dot product. -/

namespace Tridisk.Certificates.LaurentSquares

open scoped BigOperators

def mirrorPairs {n : ℕ} (p : List (Pair n)) : List (Pair n) :=
  (p.map Prod.swap).insertionSort (fun a b => pairKey a ≤ pairKey b)

def mirrorRow {n m : ℕ} (r : Row n m) : Row n m :=
  ⟨(-r.frequency.1, -r.frequency.2.1, -r.frequency.2.2), r.constant,
    mirrorPairs r.leftPairs, mirrorPairs r.rightPairs⟩

theorem mirrorPairs_sum {n : ℕ} (w : Pair n → ℤ) (p : List (Pair n))
    (hw : ∀ i, w i.swap = w i) :
    ((mirrorPairs p).map w).sum = (p.map w).sum := by
  have h : (mirrorPairs p).Perm (p.map Prod.swap) := List.perm_insertionSort _ _
  rw [(h.map w).sum_eq]
  simp [List.map_map, Function.comp_def, hw]

theorem row_error_mirror {n m k : ℕ} (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ) (r : Row n m) :
    (mirrorRow r).error c f = r.error c f := by
  unfold mirrorRow Row.error
  rw [mirrorPairs_sum, mirrorPairs_sum] <;> intro p <;>
    simp [gramEntry, pinProduct, mul_comm]

theorem rowsAbsSum_mirror_reverse {n m k : ℕ} (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ)
    (rows : List (Row n m)) : rowsAbsSum c f (rows.reverse.map mirrorRow) = rowsAbsSum c f rows := by
  simp only [rowsAbsSum, List.map_map, Function.comp_apply, row_error_mirror, List.map_reverse,
    List.sum_reverse, Function.comp_def]

end Tridisk.Certificates.LaurentSquares
