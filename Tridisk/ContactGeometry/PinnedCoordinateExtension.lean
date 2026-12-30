import Tridisk.ContactGeometry.PinnedMonomialMoments
import Tridisk.FiniteMoments.PinnedShiftExtension

/-! The last projected shifts reproduce the retained first and second
coordinate moments, without requiring their global commutation. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.FiniteMoments
open scoped ComplexOrder InnerProductSpace

variable {d N : ℕ} {G : Gram d N}

noncomputable abbrev extendedShift (hG : IsPinnedGram G) (i : Fin d) (hN : 1 ≤ N) :
    Operator (GramHilbert hG.posSemidef) :=
  pinnedExtendedShift hG (N-1) (by omega) i

theorem extendedShift_norm_le (hG : IsPinnedGram G) (i : Fin d) (hN : 1 ≤ N) :
    ‖extendedShift hG i hN‖ ≤ 1 :=
  pinnedExtendedShift_norm_le hG (show N-1<N by omega) i

theorem extendedShift_unit (hG : IsPinnedGram G) (i : Fin d) (hN : 1 ≤ N) :
    extendedShift hG i hN (pinnedUnit hG) = pinnedBasis hG (coordinateIndex i hN) := by
  rw [pinnedUnit, extendedShift,
    pinnedExtendedShift_basis hG (show N-1<N by omega) i (constantIndex d N) (by simp [constantIndex])]
  congr 1
  exact Subtype.ext (by simp [coordinateIndex, constantIndex])

theorem extendedShift_basis (hG : IsPinnedGram G) (i : Fin d) (hN : 2 ≤ N) :
    extendedShift hG i (by omega) (pinnedBasis hG (coordinateIndex i (by omega))) =
      pinnedBasis hG (coordinateSquareIndex i hN) := by
  let a := coordinateIndex i (show 1≤N by omega)
  have ha : degree a.val ≤ N-1 := by dsimp [a,coordinateIndex]; simp; omega
  rw [extendedShift,pinnedExtendedShift_basis hG (show N-1<N by omega) i a ha]
  rfl

/-- On the constant vector, a two-letter word of zero-extended shifts is the
corresponding quadratic monomial moment. -/
theorem pinnedMoment_coordinateProduct (hG : IsPinnedGram G) (hN : 2 ≤ N) (i j : Fin d) :
    polynomialMomentLinear hG.posSemidef (X i * X j) =
      (extendedShift hG i (by omega)) ((extendedShift hG j (by omega)) (pinnedUnit hG)) := by
  rw [pinnedMoment_X_mul_X hG hN i j,extendedShift_unit hG j (by omega)]
  let a := coordinateIndex j (show 1≤N by omega)
  have ha : degree a.val ≤ N-1 := by dsimp [a,coordinateIndex]; simp; omega
  rw [extendedShift,pinnedExtendedShift_basis hG (show N-1<N by omega) i a ha]
  congr 1
  exact Subtype.ext (add_comm ..)

end Tridisk.ContactGeometry
