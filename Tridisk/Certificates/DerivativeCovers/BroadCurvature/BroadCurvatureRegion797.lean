import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece801 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece802 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece800 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨307863255777, 384829069721⟩ ⟨0, 0⟩ broadPiece801 broadPiece802
private theorem broadPiece804 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece805 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece803 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨384829069721, 461794883666⟩ ⟨0, 0⟩ broadPiece804 broadPiece805
private theorem broadPiece799 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (384829069721) (461794883666) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece800 broadPiece803
private theorem broadPiece806 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece798 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨307863255777, 461794883666⟩ ⟨0, 0⟩ broadPiece799 broadPiece806
private theorem broadPiece810 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece811 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece809 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨461794883666, 538760697610⟩ ⟨0, 0⟩ broadPiece810 broadPiece811
private theorem broadPiece813 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece814 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece812 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨538760697610, 615726511555⟩ ⟨0, 0⟩ broadPiece813 broadPiece814
private theorem broadPiece808 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (538760697610) (615726511555) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece809 broadPiece812
private theorem broadPiece815 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece807 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨461794883666, 615726511555⟩ ⟨0, 0⟩ broadPiece808 broadPiece815
theorem broadPiece797 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (461794883666) (615726511555) ⟨-263882790667, -105553116267⟩ ⟨0, 0⟩ broadPiece798 broadPiece807

end Tridisk.Certificates.TriangleDerivativeChecks
