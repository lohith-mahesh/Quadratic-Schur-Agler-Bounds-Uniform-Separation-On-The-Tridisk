import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients0

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region10 : OutsideWitness retained box10 coeff10 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region11 : OutsideWitness retained box11 coeff11 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region9 : OutsideWitness retained box9 coeff9 :=
  outsideWitness_of_split (a := coeff9) (axis := .first) (by decide +kernel)
    (by decide +kernel) region10 region11

theorem region13 : OutsideWitness retained box13 coeff13 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region17 : OutsideWitness retained box17 coeff17 :=
  outsideWitness_of_check (n := 2) (axis := .second) (by decide +kernel)

theorem region18 : OutsideWitness retained box18 coeff18 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region16 : OutsideWitness retained box16 coeff16 :=
  outsideWitness_of_split (a := coeff16) (axis := .first) (by decide +kernel)
    (by decide +kernel) region17 region18

theorem region20 : OutsideWitness retained box20 coeff20 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region23 : OutsideWitness retained box23 coeff23 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region25 : OutsideWitness retained box25 coeff25 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region27 : OutsideWitness retained box27 coeff27 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region28 : OutsideWitness retained box28 coeff28 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region26 : OutsideWitness retained box26 coeff26 :=
  outsideWitness_of_split (a := coeff26) (axis := .second) (by decide +kernel)
    (by decide +kernel) region27 region28

theorem region24 : OutsideWitness retained box24 coeff24 :=
  outsideWitness_of_split (a := coeff24) (axis := .first) (by decide +kernel)
    (by decide +kernel) region25 region26

theorem region22 : OutsideWitness retained box22 coeff22 :=
  outsideWitness_of_split (a := coeff22) (axis := .third) (by decide +kernel)
    (by decide +kernel) region23 region24

theorem region29 : OutsideWitness retained box29 coeff29 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region21 : OutsideWitness retained box21 coeff21 :=
  outsideWitness_of_split (a := coeff21) (axis := .second) (by decide +kernel)
    (by decide +kernel) region22 region29

theorem region19 : OutsideWitness retained box19 coeff19 :=
  outsideWitness_of_split (a := coeff19) (axis := .first) (by decide +kernel)
    (by decide +kernel) region20 region21

theorem region15 : OutsideWitness retained box15 coeff15 :=
  outsideWitness_of_split (a := coeff15) (axis := .third) (by decide +kernel)
    (by decide +kernel) region16 region19

theorem region30 : OutsideWitness retained box30 coeff30 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region14 : OutsideWitness retained box14 coeff14 :=
  outsideWitness_of_split (a := coeff14) (axis := .second) (by decide +kernel)
    (by decide +kernel) region15 region30

theorem region12 : OutsideWitness retained box12 coeff12 :=
  outsideWitness_of_split (a := coeff12) (axis := .first) (by decide +kernel)
    (by decide +kernel) region13 region14

theorem region8 : OutsideWitness retained box8 coeff8 :=
  outsideWitness_of_split (a := coeff8) (axis := .third) (by decide +kernel)
    (by decide +kernel) region9 region12

theorem region31 : OutsideWitness retained box31 coeff31 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
