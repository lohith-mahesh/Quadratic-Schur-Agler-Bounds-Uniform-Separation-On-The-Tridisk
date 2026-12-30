import Tridisk.FiniteMoments.PinnedShiftExtension
import Tridisk.ContactGeometry.PinnedMonomialMoments

/-! Projected shift orbits for the first two degrees. The monomial
coefficient identities are shared with contact interpolation. -/

namespace Tridisk.FiniteMoments

open MvPolynomial Tridisk.ContactGeometry
open scoped ComplexOrder

variable {d : ℕ} {G : Gram d 2}

theorem pinnedMomentVector_linear (hG : IsPinnedGram G) (i : Fin d) :
    pinnedMomentVector hG (X i) =
      pinnedExtendedShift hG 1 (by decide) i (pinnedUnit hG) := by
  change polynomialMomentLinear hG.posSemidef (X i) = _
  rw [pinnedMoment_X hG i (by decide), pinnedUnit,
    pinnedExtendedShift_basis hG (by decide) i _ (by simp [constantIndex])]
  congr 1
  apply Subtype.ext
  simp [constantIndex, coordinateIndex]

theorem pinnedMomentVector_pair (hG : IsPinnedGram G) (i j : Fin d) :
    pinnedMomentVector hG (X i*X j) =
      pinnedExtendedShift hG 1 (by decide) i
        (pinnedExtendedShift hG 1 (by decide) j (pinnedUnit hG)) := by
  rw [← pinnedMomentVector_linear hG j]
  change polynomialMomentLinear hG.posSemidef (X i*X j) =
    pinnedExtendedShift hG 1 (by decide) i (polynomialMomentLinear hG.posSemidef (X j))
  rw [pinnedMoment_X_mul_X hG (by decide), pinnedMoment_X hG j (by decide),
    pinnedExtendedShift_basis hG (by decide) i _ (by simp [coordinateIndex])]
  congr 1
  apply Subtype.ext
  simp [coordinateProductIndex, coordinateIndex, add_comm]

end Tridisk.FiniteMoments
