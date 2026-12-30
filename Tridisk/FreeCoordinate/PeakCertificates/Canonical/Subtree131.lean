import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients4

/-! A disjoint exact subdivision subtree of the canonical contact chart. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region134 : OutsideWitness retained box134 coeff134 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region136 : OutsideWitness retained box136 coeff136 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region138 : OutsideWitness retained box138 coeff138 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region139 : OutsideWitness retained box139 coeff139 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region137 : OutsideWitness retained box137 coeff137 :=
  outsideWitness_of_split (a := coeff137) (axis := .second) (by decide +kernel)
    (by decide +kernel) region138 region139

theorem region135 : OutsideWitness retained box135 coeff135 :=
  outsideWitness_of_split (a := coeff135) (axis := .first) (by decide +kernel)
    (by decide +kernel) region136 region137

theorem region133 : OutsideWitness retained box133 coeff133 :=
  outsideWitness_of_split (a := coeff133) (axis := .third) (by decide +kernel)
    (by decide +kernel) region134 region135

theorem region140 : OutsideWitness retained box140 coeff140 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region132 : OutsideWitness retained box132 coeff132 :=
  outsideWitness_of_split (a := coeff132) (axis := .second) (by decide +kernel)
    (by decide +kernel) region133 region140

theorem region143 : OutsideWitness retained box143 coeff143 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region147 : OutsideWitness retained box147 coeff147 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region149 : OutsideWitness retained box149 coeff149 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region150 : OutsideWitness retained box150 coeff150 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region148 : OutsideWitness retained box148 coeff148 :=
  outsideWitness_of_split (a := coeff148) (axis := .first) (by decide +kernel)
    (by decide +kernel) region149 region150

theorem region146 : OutsideWitness retained box146 coeff146 :=
  outsideWitness_of_split (a := coeff146) (axis := .third) (by decide +kernel)
    (by decide +kernel) region147 region148

theorem region151 : OutsideWitness retained box151 coeff151 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region145 : OutsideWitness retained box145 coeff145 :=
  outsideWitness_of_split (a := coeff145) (axis := .second) (by decide +kernel)
    (by decide +kernel) region146 region151

theorem region152 : OutsideWitness retained box152 coeff152 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region144 : OutsideWitness retained box144 coeff144 :=
  outsideWitness_of_split (a := coeff144) (axis := .first) (by decide +kernel)
    (by decide +kernel) region145 region152

theorem region142 : OutsideWitness retained box142 coeff142 :=
  outsideWitness_of_split (a := coeff142) (axis := .third) (by decide +kernel)
    (by decide +kernel) region143 region144

theorem region153 : OutsideWitness retained box153 coeff153 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region141 : OutsideWitness retained box141 coeff141 :=
  outsideWitness_of_split (a := coeff141) (axis := .second) (by decide +kernel)
    (by decide +kernel) region142 region153

theorem region131 : OutsideWitness retained box131 coeff131 :=
  outsideWitness_of_split (a := coeff131) (axis := .first) (by decide +kernel)
    (by decide +kernel) region132 region141

end Tridisk.FreeCoordinate.PeakCertificate22
