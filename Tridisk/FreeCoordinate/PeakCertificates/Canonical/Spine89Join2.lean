import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Edges2
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Join1

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region243 : OutsideWitness retained box243 coeff243 :=
  outsideWitness_of_split (a := coeff243) (axis := .second) edge243Left edge243Right region244 region245

theorem region97 : OutsideWitness retained box97 coeff97 :=
  outsideWitness_of_split (a := coeff97) (axis := .first) edge97Left edge97Right region98 region243

theorem region254 : OutsideWitness retained box254 coeff254 :=
  outsideWitness_of_split (a := coeff254) (axis := .first) edge254Left edge254Right region255 region256

theorem region96 : OutsideWitness retained box96 coeff96 :=
  outsideWitness_of_split (a := coeff96) (axis := .third) edge96Left edge96Right region97 region254

theorem region257 : OutsideWitness retained box257 coeff257 :=
  outsideWitness_of_split (a := coeff257) (axis := .third) edge257Left edge257Right region258 region259

theorem region95 : OutsideWitness retained box95 coeff95 :=
  outsideWitness_of_split (a := coeff95) (axis := .second) edge95Left edge95Right region96 region257

theorem region260 : OutsideWitness retained box260 coeff260 :=
  outsideWitness_of_split (a := coeff260) (axis := .second) edge260Left edge260Right region261 region262

theorem region94 : OutsideWitness retained box94 coeff94 :=
  outsideWitness_of_split (a := coeff94) (axis := .first) edge94Left edge94Right region95 region260

theorem region93 : OutsideWitness retained box93 coeff93 :=
  outsideWitness_of_split (a := coeff93) (axis := .third) edge93Left edge93Right region94 region263

theorem region92 : OutsideWitness retained box92 coeff92 :=
  outsideWitness_of_split (a := coeff92) (axis := .second) edge92Left edge92Right region93 region264

theorem region91 : OutsideWitness retained box91 coeff91 :=
  outsideWitness_of_split (a := coeff91) (axis := .first) edge91Left edge91Right region92 region265

theorem region90 : OutsideWitness retained box90 coeff90 :=
  outsideWitness_of_split (a := coeff90) (axis := .third) edge90Left edge90Right region91 region266

theorem region89 : OutsideWitness retained box89 coeff89 :=
  outsideWitness_of_split (a := coeff89) (axis := .second) edge89Left edge89Right region90 region267

end Tridisk.FreeCoordinate.PeakCertificate22
