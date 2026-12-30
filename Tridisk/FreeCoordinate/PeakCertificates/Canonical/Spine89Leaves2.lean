import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients2

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region99 : OutsideWitness retained box99 coeff99 :=
  outsideWitness_of_check (n := 1) (axis := .third) (by decide +kernel)

theorem region105 : OutsideWitness retained box105 coeff105 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region106 : OutsideWitness retained box106 coeff106 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region107 : OutsideWitness retained box107 coeff107 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
