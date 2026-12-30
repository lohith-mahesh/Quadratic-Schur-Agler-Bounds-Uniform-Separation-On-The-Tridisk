import Tridisk.FreeCoordinate.LaurentRows
import Tridisk.Certificates.LaurentRowsPermutation

/-! Kernel comparisons for the explicit frequency grouping. The nine
integer ℓ¹ sums are checked independently. -/

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

def sosFactor (j : Fin 24) (i : Fin 35) : ℤ := squareRows i j

def verifyRow (r : Row 9 35) : Bool :=
  ((decide (r.constant = 0 ∨ r.frequency = (0, 0, 0))) &&
    (r.leftPairs.all fun p =>
      decide (difference (pinnedExponents p.1) (pinnedExponents p.2) = r.frequency))) &&
    (r.rightPairs.all fun p =>
      decide (difference (squareExponents p.1) (squareExponents p.2) = r.frequency))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem laurentRows_checked : laurentRows.all verifyRow = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pinPairs_match :
    smallPermutationCheck (laurentRows.flatMap Row.leftPairs) (pairs 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem gramPairs_match :
    smallPermutationCheck (laurentRows.flatMap Row.rightPairs) (pairs 35) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem constant_match : (laurentRows.map Row.constant).sum = 100650000 ^ 2 := by
  decide +kernel

theorem errorSpectrum_eq_groups :
    errorSpectrum = groupedSpectrum scaledPin sosFactor laurentRows := by
  refine squareResidual_eq_groupedSpectrum _ _ _ _ _ _
    constant_match ?_ (smallPermutationCheck_sound pinPairs_match) (smallPermutationCheck_sound gramPairs_match) ?_ ?_
  · intro r hr hn
    have h := List.all_eq_true.mp laurentRows_checked r hr
    simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.resolve_left hn
  · intro r hr p hp
    have h := List.all_eq_true.mp laurentRows_checked r hr
    simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 p hp)
  · intro r hr p hp
    have h := List.all_eq_true.mp laurentRows_checked r hr
    simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact of_decide_eq_true (List.all_eq_true.mp h.2 p hp)

end Tridisk.FreeCoordinate
