import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Replay2
import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Coefficients2

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region8 : OutsideWitness retained box8 coeff8 :=
  outsideWitness_of_split (a := coeff8) (axis := .third) (by decide +kernel)
    (by decide +kernel) region9 region54

theorem region69 : OutsideWitness retained box69 coeff69 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region7 : OutsideWitness retained box7 coeff7 :=
  outsideWitness_of_split (a := coeff7) (axis := .second) (by decide +kernel)
    (by decide +kernel) region8 region69

theorem region72 : OutsideWitness retained box72 coeff72 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region75 : OutsideWitness retained box75 coeff75 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region76 : OutsideWitness retained box76 coeff76 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region74 : OutsideWitness retained box74 coeff74 :=
  outsideWitness_of_split (a := coeff74) (axis := .second) (by decide +kernel)
    (by decide +kernel) region75 region76

theorem region77 : OutsideWitness retained box77 coeff77 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region73 : OutsideWitness retained box73 coeff73 :=
  outsideWitness_of_split (a := coeff73) (axis := .first) (by decide +kernel)
    (by decide +kernel) region74 region77

theorem region71 : OutsideWitness retained box71 coeff71 :=
  outsideWitness_of_split (a := coeff71) (axis := .third) (by decide +kernel)
    (by decide +kernel) region72 region73

theorem region78 : OutsideWitness retained box78 coeff78 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region70 : OutsideWitness retained box70 coeff70 :=
  outsideWitness_of_split (a := coeff70) (axis := .second) (by decide +kernel)
    (by decide +kernel) region71 region78

theorem region6 : OutsideWitness retained box6 coeff6 :=
  outsideWitness_of_split (a := coeff6) (axis := .first) (by decide +kernel)
    (by decide +kernel) region7 region70

theorem region80 : OutsideWitness retained box80 coeff80 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region83 : OutsideWitness retained box83 coeff83 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region84 : OutsideWitness retained box84 coeff84 :=
  outsideWitness_of_check (n := 1) (axis := .first) (by decide +kernel)

theorem region82 : OutsideWitness retained box82 coeff82 :=
  outsideWitness_of_split (a := coeff82) (axis := .third) (by decide +kernel)
    (by decide +kernel) region83 region84

theorem region85 : OutsideWitness retained box85 coeff85 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region81 : OutsideWitness retained box81 coeff81 :=
  outsideWitness_of_split (a := coeff81) (axis := .second) (by decide +kernel)
    (by decide +kernel) region82 region85

theorem region79 : OutsideWitness retained box79 coeff79 :=
  outsideWitness_of_split (a := coeff79) (axis := .first) (by decide +kernel)
    (by decide +kernel) region80 region81

end Tridisk.FreeCoordinate.FlatExteriorChart220
