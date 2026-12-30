import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Replay0
import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Coefficients1

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region34 : OutsideWitness retained box34 coeff34 :=
  outsideWitness_of_split (a := coeff34) (axis := .second) (by decide +kernel)
    (by decide +kernel) region35 region36

theorem region32 : OutsideWitness retained box32 coeff32 :=
  outsideWitness_of_split (a := coeff32) (axis := .first) (by decide +kernel)
    (by decide +kernel) region33 region34

theorem region18 : OutsideWitness retained box18 coeff18 :=
  outsideWitness_of_split (a := coeff18) (axis := .third) (by decide +kernel)
    (by decide +kernel) region19 region32

theorem region37 : OutsideWitness retained box37 coeff37 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region17 : OutsideWitness retained box17 coeff17 :=
  outsideWitness_of_split (a := coeff17) (axis := .second) (by decide +kernel)
    (by decide +kernel) region18 region37

theorem region13 : OutsideWitness retained box13 coeff13 :=
  outsideWitness_of_split (a := coeff13) (axis := .first) (by decide +kernel)
    (by decide +kernel) region14 region17

theorem region11 : OutsideWitness retained box11 coeff11 :=
  outsideWitness_of_split (a := coeff11) (axis := .third) (by decide +kernel)
    (by decide +kernel) region12 region13

theorem region38 : OutsideWitness retained box38 coeff38 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region10 : OutsideWitness retained box10 coeff10 :=
  outsideWitness_of_split (a := coeff10) (axis := .second) (by decide +kernel)
    (by decide +kernel) region11 region38

theorem region41 : OutsideWitness retained box41 coeff41 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region45 : OutsideWitness retained box45 coeff45 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region48 : OutsideWitness retained box48 coeff48 :=
  outsideWitness_of_check (n := 2) (axis := .third) (by decide +kernel)

theorem region49 : OutsideWitness retained box49 coeff49 :=
  outsideWitness_of_check (n := 2) (axis := .third) (by decide +kernel)

theorem region47 : OutsideWitness retained box47 coeff47 :=
  outsideWitness_of_split (a := coeff47) (axis := .second) (by decide +kernel)
    (by decide +kernel) region48 region49

theorem region50 : OutsideWitness retained box50 coeff50 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region46 : OutsideWitness retained box46 coeff46 :=
  outsideWitness_of_split (a := coeff46) (axis := .first) (by decide +kernel)
    (by decide +kernel) region47 region50

theorem region44 : OutsideWitness retained box44 coeff44 :=
  outsideWitness_of_split (a := coeff44) (axis := .third) (by decide +kernel)
    (by decide +kernel) region45 region46

theorem region51 : OutsideWitness retained box51 coeff51 :=
  outsideWitness_of_check (n := 1) (axis := .third) (by decide +kernel)

theorem region43 : OutsideWitness retained box43 coeff43 :=
  outsideWitness_of_split (a := coeff43) (axis := .second) (by decide +kernel)
    (by decide +kernel) region44 region51

theorem region52 : OutsideWitness retained box52 coeff52 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

end Tridisk.FreeCoordinate.FlatExteriorChart220
