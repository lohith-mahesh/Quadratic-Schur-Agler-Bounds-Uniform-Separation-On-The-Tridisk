import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Replay0
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients1

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region7 : OutsideWitness retained box7 coeff7 :=
  outsideWitness_of_split (a := coeff7) (axis := .second) (by decide +kernel)
    (by decide +kernel) region8 region31

theorem region34 : OutsideWitness retained box34 coeff34 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region38 : OutsideWitness retained box38 coeff38 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region42 : OutsideWitness retained box42 coeff42 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region45 : OutsideWitness retained box45 coeff45 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region47 : OutsideWitness retained box47 coeff47 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region51 : OutsideWitness retained box51 coeff51 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region53 : OutsideWitness retained box53 coeff53 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region54 : OutsideWitness retained box54 coeff54 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region52 : OutsideWitness retained box52 coeff52 :=
  outsideWitness_of_split (a := coeff52) (axis := .first) (by decide +kernel)
    (by decide +kernel) region53 region54

theorem region50 : OutsideWitness retained box50 coeff50 :=
  outsideWitness_of_split (a := coeff50) (axis := .third) (by decide +kernel)
    (by decide +kernel) region51 region52

theorem region55 : OutsideWitness retained box55 coeff55 :=
  outsideWitness_of_check (n := 4) (axis := .third) (by decide +kernel)

theorem region49 : OutsideWitness retained box49 coeff49 :=
  outsideWitness_of_split (a := coeff49) (axis := .second) (by decide +kernel)
    (by decide +kernel) region50 region55

theorem region58 : OutsideWitness retained box58 coeff58 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region59 : OutsideWitness retained box59 coeff59 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region57 : OutsideWitness retained box57 coeff57 :=
  outsideWitness_of_split (a := coeff57) (axis := .third) (by decide +kernel)
    (by decide +kernel) region58 region59

theorem region61 : OutsideWitness retained box61 coeff61 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region65 : OutsideWitness retained box65 coeff65 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region66 : OutsideWitness retained box66 coeff66 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region64 : OutsideWitness retained box64 coeff64 :=
  outsideWitness_of_split (a := coeff64) (axis := .third) (by decide +kernel)
    (by decide +kernel) region65 region66

theorem region67 : OutsideWitness retained box67 coeff67 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region63 : OutsideWitness retained box63 coeff63 :=
  outsideWitness_of_split (a := coeff63) (axis := .second) (by decide +kernel)
    (by decide +kernel) region64 region67

theorem region68 : OutsideWitness retained box68 coeff68 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region62 : OutsideWitness retained box62 coeff62 :=
  outsideWitness_of_split (a := coeff62) (axis := .first) (by decide +kernel)
    (by decide +kernel) region63 region68

end Tridisk.FreeCoordinate.PeakCertificate22
