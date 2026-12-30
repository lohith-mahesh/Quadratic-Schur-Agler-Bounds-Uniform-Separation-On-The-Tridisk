import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Join2
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Subtree76
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Replay9
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients7

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region75 : OutsideWitness retained box75 coeff75 :=
  outsideWitness_of_split (a := coeff75) (axis := .first) (by decide +kernel)
    (by decide +kernel) region76 region89

theorem region5 : OutsideWitness retained box5 coeff5 :=
  outsideWitness_of_split (a := coeff5) (axis := .third) (by decide +kernel)
    (by decide +kernel) region6 region75

end Tridisk.FreeCoordinate.PeakCertificate22
