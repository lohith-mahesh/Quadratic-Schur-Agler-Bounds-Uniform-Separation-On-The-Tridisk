import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients3

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region108 : OutsideWitness retained box108 coeff108 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
