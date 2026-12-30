import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients7

/-! Exact exterior regions outside the central canonical branches. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region268 : OutsideWitness retained box268 coeff268 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region271 : OutsideWitness retained box271 coeff271 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region272 : OutsideWitness retained box272 coeff272 :=
  outsideWitness_of_check (n := 3) (axis := .first) (by decide +kernel)

theorem region270 : OutsideWitness retained box270 coeff270 :=
  outsideWitness_of_split (a := coeff270) (axis := .third) (by decide +kernel)
    (by decide +kernel) region271 region272

theorem region273 : OutsideWitness retained box273 coeff273 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region269 : OutsideWitness retained box269 coeff269 :=
  outsideWitness_of_split (a := coeff269) (axis := .second) (by decide +kernel)
    (by decide +kernel) region270 region273

theorem region275 : OutsideWitness retained box275 coeff275 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region276 : OutsideWitness retained box276 coeff276 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region274 : OutsideWitness retained box274 coeff274 :=
  outsideWitness_of_split (a := coeff274) (axis := .first) (by decide +kernel)
    (by decide +kernel) region275 region276

theorem region277 : OutsideWitness retained box277 coeff277 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region279 : OutsideWitness retained box279 coeff279 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region280 : OutsideWitness retained box280 coeff280 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region278 : OutsideWitness retained box278 coeff278 :=
  outsideWitness_of_split (a := coeff278) (axis := .second) (by decide +kernel)
    (by decide +kernel) region279 region280

end Tridisk.FreeCoordinate.PeakCertificate22
