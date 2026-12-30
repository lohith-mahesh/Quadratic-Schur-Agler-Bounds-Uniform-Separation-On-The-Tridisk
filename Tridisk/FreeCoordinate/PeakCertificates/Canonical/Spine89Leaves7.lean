import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients7

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region252 : OutsideWitness retained box252 coeff252 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region253 : OutsideWitness retained box253 coeff253 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region255 : OutsideWitness retained box255 coeff255 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region256 : OutsideWitness retained box256 coeff256 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region258 : OutsideWitness retained box258 coeff258 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region259 : OutsideWitness retained box259 coeff259 :=
  outsideWitness_of_check (n := 1) (axis := .first) (by decide +kernel)

theorem region261 : OutsideWitness retained box261 coeff261 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region262 : OutsideWitness retained box262 coeff262 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region263 : OutsideWitness retained box263 coeff263 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region264 : OutsideWitness retained box264 coeff264 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region265 : OutsideWitness retained box265 coeff265 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region266 : OutsideWitness retained box266 coeff266 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region267 : OutsideWitness retained box267 coeff267 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
