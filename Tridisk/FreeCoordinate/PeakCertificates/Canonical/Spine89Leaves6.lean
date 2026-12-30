import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients6

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region216 : OutsideWitness retained box216 coeff216 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region217 : OutsideWitness retained box217 coeff217 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region218 : OutsideWitness retained box218 coeff218 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region219 : OutsideWitness retained box219 coeff219 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region222 : OutsideWitness retained box222 coeff222 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region225 : OutsideWitness retained box225 coeff225 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region226 : OutsideWitness retained box226 coeff226 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region227 : OutsideWitness retained box227 coeff227 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region228 : OutsideWitness retained box228 coeff228 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region230 : OutsideWitness retained box230 coeff230 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region234 : OutsideWitness retained box234 coeff234 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region235 : OutsideWitness retained box235 coeff235 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region236 : OutsideWitness retained box236 coeff236 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region237 : OutsideWitness retained box237 coeff237 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region239 : OutsideWitness retained box239 coeff239 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region241 : OutsideWitness retained box241 coeff241 :=
  outsideWitness_of_check (n := 2) (axis := .third) (by decide +kernel)

theorem region242 : OutsideWitness retained box242 coeff242 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region244 : OutsideWitness retained box244 coeff244 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region248 : OutsideWitness retained box248 coeff248 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region249 : OutsideWitness retained box249 coeff249 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region250 : OutsideWitness retained box250 coeff250 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

end Tridisk.FreeCoordinate.PeakCertificate22
