import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Edges0
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Leaves2
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Leaves3
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Leaves4
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Leaves6
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Spine89Leaves7
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Subtree110
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Subtree131
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Subtree159
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Subtree194

/-! Disjoint exact arithmetic checks for the deepest canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region104 : OutsideWitness retained box104 coeff104 :=
  outsideWitness_of_split (a := coeff104) (axis := .first) edge104Left edge104Right region105 region106

theorem region103 : OutsideWitness retained box103 coeff103 :=
  outsideWitness_of_split (a := coeff103) (axis := .third) edge103Left edge103Right region104 region107

theorem region102 : OutsideWitness retained box102 coeff102 :=
  outsideWitness_of_split (a := coeff102) (axis := .second) edge102Left edge102Right region103 region108

theorem region158 : OutsideWitness retained box158 coeff158 :=
  outsideWitness_of_split (a := coeff158) (axis := .first) edge158Left edge158Right region159 region194

theorem region215 : OutsideWitness retained box215 coeff215 :=
  outsideWitness_of_split (a := coeff215) (axis := .first) edge215Left edge215Right region216 region217

theorem region157 : OutsideWitness retained box157 coeff157 :=
  outsideWitness_of_split (a := coeff157) (axis := .third) edge157Left edge157Right region158 region215

theorem region156 : OutsideWitness retained box156 coeff156 :=
  outsideWitness_of_split (a := coeff156) (axis := .second) edge156Left edge156Right region157 region218

theorem region154 : OutsideWitness retained box154 coeff154 :=
  outsideWitness_of_split (a := coeff154) (axis := .first) edge154Left edge154Right region155 region156

theorem region130 : OutsideWitness retained box130 coeff130 :=
  outsideWitness_of_split (a := coeff130) (axis := .third) edge130Left edge130Right region131 region154

theorem region129 : OutsideWitness retained box129 coeff129 :=
  outsideWitness_of_split (a := coeff129) (axis := .second) edge129Left edge129Right region130 region219

theorem region224 : OutsideWitness retained box224 coeff224 :=
  outsideWitness_of_split (a := coeff224) (axis := .second) edge224Left edge224Right region225 region226

theorem region223 : OutsideWitness retained box223 coeff223 :=
  outsideWitness_of_split (a := coeff223) (axis := .first) edge223Left edge223Right region224 region227

theorem region221 : OutsideWitness retained box221 coeff221 :=
  outsideWitness_of_split (a := coeff221) (axis := .third) edge221Left edge221Right region222 region223

theorem region220 : OutsideWitness retained box220 coeff220 :=
  outsideWitness_of_split (a := coeff220) (axis := .second) edge220Left edge220Right region221 region228

theorem region128 : OutsideWitness retained box128 coeff128 :=
  outsideWitness_of_split (a := coeff128) (axis := .first) edge128Left edge128Right region129 region220

end Tridisk.FreeCoordinate.PeakCertificate22
