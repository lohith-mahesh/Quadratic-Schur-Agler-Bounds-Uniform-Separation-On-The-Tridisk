import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients2

/-! A disjoint exact subdivision subtree of the canonical contact chart. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region79 : OutsideWitness retained box79 coeff79 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region83 : OutsideWitness retained box83 coeff83 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region84 : OutsideWitness retained box84 coeff84 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region82 : OutsideWitness retained box82 coeff82 :=
  outsideWitness_of_split (a := coeff82) (axis := .first) (by decide +kernel)
    (by decide +kernel) region83 region84

theorem region85 : OutsideWitness retained box85 coeff85 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region81 : OutsideWitness retained box81 coeff81 :=
  outsideWitness_of_split (a := coeff81) (axis := .third) (by decide +kernel)
    (by decide +kernel) region82 region85

theorem region86 : OutsideWitness retained box86 coeff86 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region80 : OutsideWitness retained box80 coeff80 :=
  outsideWitness_of_split (a := coeff80) (axis := .second) (by decide +kernel)
    (by decide +kernel) region81 region86

theorem region78 : OutsideWitness retained box78 coeff78 :=
  outsideWitness_of_split (a := coeff78) (axis := .first) (by decide +kernel)
    (by decide +kernel) region79 region80

theorem region87 : OutsideWitness retained box87 coeff87 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region77 : OutsideWitness retained box77 coeff77 :=
  outsideWitness_of_split (a := coeff77) (axis := .third) (by decide +kernel)
    (by decide +kernel) region78 region87

theorem region88 : OutsideWitness retained box88 coeff88 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region76 : OutsideWitness retained box76 coeff76 :=
  outsideWitness_of_split (a := coeff76) (axis := .second) (by decide +kernel)
    (by decide +kernel) region77 region88

end Tridisk.FreeCoordinate.PeakCertificate22
