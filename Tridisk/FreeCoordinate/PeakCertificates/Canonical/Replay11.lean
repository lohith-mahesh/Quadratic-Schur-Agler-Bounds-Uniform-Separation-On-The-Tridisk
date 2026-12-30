import Tridisk.FreeCoordinate.PeakCertificates.Canonical.OuterRegions
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Replay10
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients7

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region4 : OutsideWitness retained box4 coeff4 :=
  outsideWitness_of_split (a := coeff4) (axis := .second) (by decide +kernel)
    (by decide +kernel) region5 region268

theorem region3 : OutsideWitness retained box3 coeff3 :=
  outsideWitness_of_split (a := coeff3) (axis := .first) (by decide +kernel)
    (by decide +kernel) region4 region269

theorem region2 : OutsideWitness retained box2 coeff2 :=
  outsideWitness_of_split (a := coeff2) (axis := .third) (by decide +kernel)
    (by decide +kernel) region3 region274

theorem region1 : OutsideWitness retained box1 coeff1 :=
  outsideWitness_of_split (a := coeff1) (axis := .second) (by decide +kernel)
    (by decide +kernel) region2 region277

theorem region0 : OutsideWitness retained box0 coeff0 :=
  outsideWitness_of_split (a := coeff0) (axis := .first) (by decide +kernel)
    (by decide +kernel) region1 region278

end Tridisk.FreeCoordinate.PeakCertificate22
