import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Replay11

/-! The canonical contact chart certificate. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

private theorem raw_checked :
    rationalTableMatches (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen 2 2 0 raw := by
  decide +kernel

private theorem root_checked : (coefficientTable raw.toCube).table = coeff0.table := by
  decide +kernel

theorem certified : OutsideWitness (fourContactRectangle 2 2 0) RationalBox.unit
    (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen 2 2 0)) := by
  have he := rationalTableMatches_sound _ _ _ _ _ _ _ raw_checked
  rw [← he]
  have ht : coefficientTable raw.toCube = coeff0 := congrArg Dense.mk root_checked
  rw [ht]
  exact region0

end Tridisk.FreeCoordinate.PeakCertificate22
