import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Replay3
import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Coefficients2

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region5 : OutsideWitness retained box5 coeff5 :=
  outsideWitness_of_split (a := coeff5) (axis := .third) (by decide +kernel)
    (by decide +kernel) region6 region79

theorem region86 : OutsideWitness retained box86 coeff86 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region4 : OutsideWitness retained box4 coeff4 :=
  outsideWitness_of_split (a := coeff4) (axis := .second) (by decide +kernel)
    (by decide +kernel) region5 region86

theorem region88 : OutsideWitness retained box88 coeff88 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region89 : OutsideWitness retained box89 coeff89 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region87 : OutsideWitness retained box87 coeff87 :=
  outsideWitness_of_split (a := coeff87) (axis := .second) (by decide +kernel)
    (by decide +kernel) region88 region89

theorem region3 : OutsideWitness retained box3 coeff3 :=
  outsideWitness_of_split (a := coeff3) (axis := .first) (by decide +kernel)
    (by decide +kernel) region4 region87

theorem region91 : OutsideWitness retained box91 coeff91 :=
  outsideWitness_of_check (n := 3) (axis := .second) (by decide +kernel)

theorem region92 : OutsideWitness retained box92 coeff92 :=
  outsideWitness_of_check (n := 3) (axis := .second) (by decide +kernel)

theorem region90 : OutsideWitness retained box90 coeff90 :=
  outsideWitness_of_split (a := coeff90) (axis := .first) (by decide +kernel)
    (by decide +kernel) region91 region92

theorem region2 : OutsideWitness retained box2 coeff2 :=
  outsideWitness_of_split (a := coeff2) (axis := .third) (by decide +kernel)
    (by decide +kernel) region3 region90

theorem region93 : OutsideWitness retained box93 coeff93 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region1 : OutsideWitness retained box1 coeff1 :=
  outsideWitness_of_split (a := coeff1) (axis := .second) (by decide +kernel)
    (by decide +kernel) region2 region93

theorem region95 : OutsideWitness retained box95 coeff95 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region96 : OutsideWitness retained box96 coeff96 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region94 : OutsideWitness retained box94 coeff94 :=
  outsideWitness_of_split (a := coeff94) (axis := .second) (by decide +kernel)
    (by decide +kernel) region95 region96

theorem region0 : OutsideWitness retained box0 coeff0 :=
  outsideWitness_of_split (a := coeff0) (axis := .first) (by decide +kernel)
    (by decide +kernel) region1 region94

end Tridisk.FreeCoordinate.FlatExteriorChart220
