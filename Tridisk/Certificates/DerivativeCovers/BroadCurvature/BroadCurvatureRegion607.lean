import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece611 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece612 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece610 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨307863255777, 346346162749⟩ ⟨0, 0⟩ broadPiece611 broadPiece612
private theorem broadPiece614 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece615 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece613 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨346346162749, 384829069721⟩ ⟨0, 0⟩ broadPiece614 broadPiece615
private theorem broadPiece609 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (346346162749) (384829069721) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece610 broadPiece613
private theorem broadPiece616 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece608 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨307863255777, 384829069721⟩ ⟨0, 0⟩ broadPiece609 broadPiece616
private theorem broadPiece620 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece621 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece619 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨384829069721, 423311976693⟩ ⟨0, 0⟩ broadPiece620 broadPiece621
private theorem broadPiece623 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece624 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece622 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨423311976693, 461794883666⟩ ⟨0, 0⟩ broadPiece623 broadPiece624
private theorem broadPiece618 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (423311976693) (461794883666) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece619 broadPiece622
private theorem broadPiece625 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece617 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨384829069721, 461794883666⟩ ⟨0, 0⟩ broadPiece618 broadPiece625
theorem broadPiece607 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (384829069721) (461794883666) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece608 broadPiece617

end Tridisk.Certificates.TriangleDerivativeChecks
