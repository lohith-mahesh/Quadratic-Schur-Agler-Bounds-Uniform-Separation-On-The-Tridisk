import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Replay1
import Tridisk.FreeCoordinate.FlatExterior.Chart220Parts.Coefficients1

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.FlatExteriorChart220
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region42 : OutsideWitness retained box42 coeff42 :=
  outsideWitness_of_split (a := coeff42) (axis := .first) (by decide +kernel)
    (by decide +kernel) region43 region52

theorem region40 : OutsideWitness retained box40 coeff40 :=
  outsideWitness_of_split (a := coeff40) (axis := .third) (by decide +kernel)
    (by decide +kernel) region41 region42

theorem region53 : OutsideWitness retained box53 coeff53 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region39 : OutsideWitness retained box39 coeff39 :=
  outsideWitness_of_split (a := coeff39) (axis := .second) (by decide +kernel)
    (by decide +kernel) region40 region53

theorem region9 : OutsideWitness retained box9 coeff9 :=
  outsideWitness_of_split (a := coeff9) (axis := .first) (by decide +kernel)
    (by decide +kernel) region10 region39

theorem region55 : OutsideWitness retained box55 coeff55 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region61 : OutsideWitness retained box61 coeff61 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region62 : OutsideWitness retained box62 coeff62 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region60 : OutsideWitness retained box60 coeff60 :=
  outsideWitness_of_split (a := coeff60) (axis := .third) (by decide +kernel)
    (by decide +kernel) region61 region62

theorem region63 : OutsideWitness retained box63 coeff63 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region59 : OutsideWitness retained box59 coeff59 :=
  outsideWitness_of_split (a := coeff59) (axis := .second) (by decide +kernel)
    (by decide +kernel) region60 region63

theorem region65 : OutsideWitness retained box65 coeff65 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region66 : OutsideWitness retained box66 coeff66 :=
  outsideWitness_of_check (n := 1) (axis := .third) (by decide +kernel)

theorem region64 : OutsideWitness retained box64 coeff64 :=
  outsideWitness_of_split (a := coeff64) (axis := .second) (by decide +kernel)
    (by decide +kernel) region65 region66

theorem region58 : OutsideWitness retained box58 coeff58 :=
  outsideWitness_of_split (a := coeff58) (axis := .first) (by decide +kernel)
    (by decide +kernel) region59 region64

theorem region67 : OutsideWitness retained box67 coeff67 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region57 : OutsideWitness retained box57 coeff57 :=
  outsideWitness_of_split (a := coeff57) (axis := .third) (by decide +kernel)
    (by decide +kernel) region58 region67

theorem region68 : OutsideWitness retained box68 coeff68 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region56 : OutsideWitness retained box56 coeff56 :=
  outsideWitness_of_split (a := coeff56) (axis := .second) (by decide +kernel)
    (by decide +kernel) region57 region68

theorem region54 : OutsideWitness retained box54 coeff54 :=
  outsideWitness_of_split (a := coeff54) (axis := .first) (by decide +kernel)
    (by decide +kernel) region55 region56

end Tridisk.FreeCoordinate.FlatExteriorChart220
