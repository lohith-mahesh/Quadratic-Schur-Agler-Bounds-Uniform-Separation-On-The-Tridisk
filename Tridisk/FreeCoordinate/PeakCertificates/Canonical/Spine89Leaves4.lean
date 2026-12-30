import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients4

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region155 : OutsideWitness retained box155 coeff155 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
