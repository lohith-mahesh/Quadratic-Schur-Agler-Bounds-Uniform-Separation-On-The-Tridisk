import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Edges1
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Join0

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region233 : OutsideWitness retained box233 coeff233 :=
  outsideWitness_of_split (a := coeff233) (axis := .first) edge233Left edge233Right region234 region235

theorem region232 : OutsideWitness retained box232 coeff232 :=
  outsideWitness_of_split (a := coeff232) (axis := .third) edge232Left edge232Right region233 region236

theorem region231 : OutsideWitness retained box231 coeff231 :=
  outsideWitness_of_split (a := coeff231) (axis := .second) edge231Left edge231Right region232 region237

theorem region229 : OutsideWitness retained box229 coeff229 :=
  outsideWitness_of_split (a := coeff229) (axis := .first) edge229Left edge229Right region230 region231

theorem region127 : OutsideWitness retained box127 coeff127 :=
  outsideWitness_of_split (a := coeff127) (axis := .third) edge127Left edge127Right region128 region229

theorem region109 : OutsideWitness retained box109 coeff109 :=
  outsideWitness_of_split (a := coeff109) (axis := .second) edge109Left edge109Right region110 region127

theorem region101 : OutsideWitness retained box101 coeff101 :=
  outsideWitness_of_split (a := coeff101) (axis := .first) edge101Left edge101Right region102 region109

theorem region240 : OutsideWitness retained box240 coeff240 :=
  outsideWitness_of_split (a := coeff240) (axis := .second) edge240Left edge240Right region241 region242

theorem region238 : OutsideWitness retained box238 coeff238 :=
  outsideWitness_of_split (a := coeff238) (axis := .first) edge238Left edge238Right region239 region240

theorem region100 : OutsideWitness retained box100 coeff100 :=
  outsideWitness_of_split (a := coeff100) (axis := .third) edge100Left edge100Right region101 region238

theorem region98 : OutsideWitness retained box98 coeff98 :=
  outsideWitness_of_split (a := coeff98) (axis := .second) edge98Left edge98Right region99 region100

theorem region247 : OutsideWitness retained box247 coeff247 :=
  outsideWitness_of_split (a := coeff247) (axis := .second) edge247Left edge247Right region248 region249

theorem region246 : OutsideWitness retained box246 coeff246 :=
  outsideWitness_of_split (a := coeff246) (axis := .first) edge246Left edge246Right region247 region250

theorem region251 : OutsideWitness retained box251 coeff251 :=
  outsideWitness_of_split (a := coeff251) (axis := .first) edge251Left edge251Right region252 region253

theorem region245 : OutsideWitness retained box245 coeff245 :=
  outsideWitness_of_split (a := coeff245) (axis := .third) edge245Left edge245Right region246 region251

end Tridisk.FreeCoordinate.PeakCertificate22
