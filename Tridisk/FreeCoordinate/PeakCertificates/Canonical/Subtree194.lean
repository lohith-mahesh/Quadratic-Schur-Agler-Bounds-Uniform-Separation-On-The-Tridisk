import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients5

/-! A disjoint exact subdivision subtree of the canonical contact chart. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region198 : OutsideWitness retained box198 coeff198 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region200 : OutsideWitness retained box200 coeff200 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region202 : OutsideWitness retained box202 coeff202 :=
  outsideWitness_of_check (n := 3) (axis := .second) (by decide +kernel)

theorem region203 : OutsideWitness retained box203 coeff203 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region201 : OutsideWitness retained box201 coeff201 :=
  outsideWitness_of_split (a := coeff201) (axis := .first) (by decide +kernel)
    (by decide +kernel) region202 region203

theorem region199 : OutsideWitness retained box199 coeff199 :=
  outsideWitness_of_split (a := coeff199) (axis := .third) (by decide +kernel)
    (by decide +kernel) region200 region201

theorem region197 : OutsideWitness retained box197 coeff197 :=
  outsideWitness_of_split (a := coeff197) (axis := .second) (by decide +kernel)
    (by decide +kernel) region198 region199

theorem region204 : OutsideWitness retained box204 coeff204 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region196 : OutsideWitness retained box196 coeff196 :=
  outsideWitness_of_split (a := coeff196) (axis := .first) (by decide +kernel)
    (by decide +kernel) region197 region204

theorem region207 : OutsideWitness retained box207 coeff207 :=
  outsideWitness_of_check (n := 1) (axis := .third) (by decide +kernel)

theorem region210 : OutsideWitness retained box210 coeff210 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region211 : OutsideWitness retained box211 coeff211 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region209 : OutsideWitness retained box209 coeff209 :=
  outsideWitness_of_split (a := coeff209) (axis := .first) (by decide +kernel)
    (by decide +kernel) region210 region211

theorem region212 : OutsideWitness retained box212 coeff212 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region208 : OutsideWitness retained box208 coeff208 :=
  outsideWitness_of_split (a := coeff208) (axis := .third) (by decide +kernel)
    (by decide +kernel) region209 region212

theorem region206 : OutsideWitness retained box206 coeff206 :=
  outsideWitness_of_split (a := coeff206) (axis := .second) (by decide +kernel)
    (by decide +kernel) region207 region208

theorem region213 : OutsideWitness retained box213 coeff213 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region205 : OutsideWitness retained box205 coeff205 :=
  outsideWitness_of_split (a := coeff205) (axis := .first) (by decide +kernel)
    (by decide +kernel) region206 region213

theorem region195 : OutsideWitness retained box195 coeff195 :=
  outsideWitness_of_split (a := coeff195) (axis := .third) (by decide +kernel)
    (by decide +kernel) region196 region205

theorem region214 : OutsideWitness retained box214 coeff214 :=
  outsideWitness_of_check (n := 2) (axis := .third) (by decide +kernel)

theorem region194 : OutsideWitness retained box194 coeff194 :=
  outsideWitness_of_split (a := coeff194) (axis := .second) (by decide +kernel)
    (by decide +kernel) region195 region214

end Tridisk.FreeCoordinate.PeakCertificate22
