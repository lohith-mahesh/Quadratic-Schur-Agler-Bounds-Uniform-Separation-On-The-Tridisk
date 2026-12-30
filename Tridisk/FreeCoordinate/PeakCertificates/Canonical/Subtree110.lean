import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients3

/-! A disjoint exact subdivision subtree of the canonical contact chart. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region113 : OutsideWitness retained box113 coeff113 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region116 : OutsideWitness retained box116 coeff116 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region117 : OutsideWitness retained box117 coeff117 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region115 : OutsideWitness retained box115 coeff115 :=
  outsideWitness_of_split (a := coeff115) (axis := .first) (by decide +kernel)
    (by decide +kernel) region116 region117

theorem region119 : OutsideWitness retained box119 coeff119 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region121 : OutsideWitness retained box121 coeff121 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region122 : OutsideWitness retained box122 coeff122 :=
  outsideWitness_of_check (n := 4) (axis := .third) (by decide +kernel)

theorem region120 : OutsideWitness retained box120 coeff120 :=
  outsideWitness_of_split (a := coeff120) (axis := .second) (by decide +kernel)
    (by decide +kernel) region121 region122

theorem region118 : OutsideWitness retained box118 coeff118 :=
  outsideWitness_of_split (a := coeff118) (axis := .first) (by decide +kernel)
    (by decide +kernel) region119 region120

theorem region114 : OutsideWitness retained box114 coeff114 :=
  outsideWitness_of_split (a := coeff114) (axis := .third) (by decide +kernel)
    (by decide +kernel) region115 region118

theorem region112 : OutsideWitness retained box112 coeff112 :=
  outsideWitness_of_split (a := coeff112) (axis := .second) (by decide +kernel)
    (by decide +kernel) region113 region114

theorem region123 : OutsideWitness retained box123 coeff123 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region111 : OutsideWitness retained box111 coeff111 :=
  outsideWitness_of_split (a := coeff111) (axis := .first) (by decide +kernel)
    (by decide +kernel) region112 region123

theorem region125 : OutsideWitness retained box125 coeff125 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region126 : OutsideWitness retained box126 coeff126 :=
  outsideWitness_of_check (n := 2) (axis := .second) (by decide +kernel)

theorem region124 : OutsideWitness retained box124 coeff124 :=
  outsideWitness_of_split (a := coeff124) (axis := .first) (by decide +kernel)
    (by decide +kernel) region125 region126

theorem region110 : OutsideWitness retained box110 coeff110 :=
  outsideWitness_of_split (a := coeff110) (axis := .third) (by decide +kernel)
    (by decide +kernel) region111 region124

end Tridisk.FreeCoordinate.PeakCertificate22
