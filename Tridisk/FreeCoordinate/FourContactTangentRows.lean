import Tridisk.FreeCoordinate.FourContactRowCoordinates

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

set_option maxHeartbeats 120000

def directionOfRow (d : Fin 3) : Fin 5 := ⟨d.val + 2, by omega⟩

theorem tangent_row (c : Fin 20 → ℝ) (s : Fin 4) (d : Fin 3) :
    rowApplication c (rowIndex s (directionOfRow d)) =
      -(conj (complexPair (phaseNumerator s)) * rawVariation c s d).im := by
  unfold rowApplication rawVariation
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  have hmod : (rowIndex s (directionOfRow d)).val % 5 = d.val + 2 :=
    kind_rowIndex s (directionOfRow d)
  have hd : (⟨d.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = d := by
    ext; exact Nat.mod_eq_of_lt d.isLt
  simp only [exactJetEntry, contact_rowIndex, hmod, hd, mono_left, mono_right,
    col_left, col_right, if_true, if_false, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [Finset.mul_sum, im_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := complexPair_mul (gconj (phaseNumerator s)) (monomialNumerator s m)
  rw [complexPair_conj] at h
  rw [show conj (complexPair (phaseNumerator s)) *
        ((exponent m d : ℂ) * complexCoefficient c m * complexPair (monomialNumerator s m)) =
      (exponent m d : ℂ) * complexCoefficient c m *
        complexPair (gmul (gconj (phaseNumerator s)) (monomialNumerator s m)) by rw [h]; ring]
  simp only [mul_im, mul_re, Complex.natCast_re, Complex.natCast_im,
    complexCoefficient, complexPair, mul_zero, zero_mul, sub_zero, zero_add, add_zero]
  ring


end Tridisk.FreeCoordinate.FourContact
