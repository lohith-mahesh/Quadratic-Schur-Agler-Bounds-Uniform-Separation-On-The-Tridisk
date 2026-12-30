import Tridisk.FreeCoordinate.FourContactRowCoordinates

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

set_option maxHeartbeats 120000

theorem value_row_re (c : Fin 20 → ℝ) (s : Fin 4) :
    rowApplication c (rowIndex s 0) = (phaseDenominator s : ℝ) * (rawValue c s).re := by
  unfold rowApplication rawValue
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [exactJetEntry, contact_rowIndex, kind_rowIndex, mono_left, mono_right,
    col_left, col_right, if_true, if_false, Int.cast_mul, Int.cast_neg,
    re_sum, mul_re, complexCoefficient, complexPair, Finset.mul_sum, Fin.val_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem value_row_im (c : Fin 20 → ℝ) (s : Fin 4) :
    rowApplication c (rowIndex s 1) = (phaseDenominator s : ℝ) * (rawValue c s).im := by
  unfold rowApplication rawValue
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [exactJetEntry, contact_rowIndex, kind_rowIndex, mono_left, mono_right,
    col_left, col_right, if_true, if_false, Int.cast_mul, Int.cast_neg,
    im_sum, mul_im, complexCoefficient, complexPair, Finset.mul_sum, Fin.val_one]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring


end Tridisk.FreeCoordinate.FourContact
