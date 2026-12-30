import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Replay4

/-! The large flat-contact chart certificate. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

private theorem raw_checked :
    rationalTableMatches flatIntegerCoefficients (flatScaledValue ^ 2) 1 2 2 0 raw := by
  decide +kernel

private theorem root_checked : (coefficientTable raw.toCube).table = coeff0.table := by
  decide +kernel

theorem certified : OutsideWitness (flatWideBox) RationalBox.unit
    (coefficientTable (defect flatIntegerCoefficients flatScaledValue 2 2 0)) := by
  have he := rationalTableMatches_sound _ _ _ _ _ _ _ raw_checked
  rw [← flatInteger_defect_eq, ← he]
  have ht : coefficientTable raw.toCube = coeff0 := congrArg Dense.mk root_checked
  rw [ht]
  exact region0

end Tridisk.FreeCoordinate.FlatExteriorChart220
