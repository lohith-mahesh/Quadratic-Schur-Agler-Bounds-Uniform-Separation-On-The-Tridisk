import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Coefficients1

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region12 : OutsideWitness retained box12 coeff12 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region15 : OutsideWitness retained box15 coeff15 :=
  outsideWitness_of_check (n := 4) (axis := .third) (by decide +kernel)

theorem region16 : OutsideWitness retained box16 coeff16 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region14 : OutsideWitness retained box14 coeff14 :=
  outsideWitness_of_split (a := coeff14) (axis := .second) (by decide +kernel)
    (by decide +kernel) region15 region16

theorem region22 : OutsideWitness retained box22 coeff22 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region23 : OutsideWitness retained box23 coeff23 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region21 : OutsideWitness retained box21 coeff21 :=
  outsideWitness_of_split (a := coeff21) (axis := .third) (by decide +kernel)
    (by decide +kernel) region22 region23

theorem region24 : OutsideWitness retained box24 coeff24 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region20 : OutsideWitness retained box20 coeff20 :=
  outsideWitness_of_split (a := coeff20) (axis := .second) (by decide +kernel)
    (by decide +kernel) region21 region24

theorem region27 : OutsideWitness retained box27 coeff27 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region29 : OutsideWitness retained box29 coeff29 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region30 : OutsideWitness retained box30 coeff30 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region28 : OutsideWitness retained box28 coeff28 :=
  outsideWitness_of_split (a := coeff28) (axis := .first) (by decide +kernel)
    (by decide +kernel) region29 region30

theorem region26 : OutsideWitness retained box26 coeff26 :=
  outsideWitness_of_split (a := coeff26) (axis := .third) (by decide +kernel)
    (by decide +kernel) region27 region28

theorem region31 : OutsideWitness retained box31 coeff31 :=
  outsideWitness_of_check (n := 2) (axis := .third) (by decide +kernel)

theorem region25 : OutsideWitness retained box25 coeff25 :=
  outsideWitness_of_split (a := coeff25) (axis := .second) (by decide +kernel)
    (by decide +kernel) region26 region31

theorem region19 : OutsideWitness retained box19 coeff19 :=
  outsideWitness_of_split (a := coeff19) (axis := .first) (by decide +kernel)
    (by decide +kernel) region20 region25

theorem region33 : OutsideWitness retained box33 coeff33 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region35 : OutsideWitness retained box35 coeff35 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region36 : OutsideWitness retained box36 coeff36 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

end Tridisk.FreeCoordinate.FlatExteriorChart220
