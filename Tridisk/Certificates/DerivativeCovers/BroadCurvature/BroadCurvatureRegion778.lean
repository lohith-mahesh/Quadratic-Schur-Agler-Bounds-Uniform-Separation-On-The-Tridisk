import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece782 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece783 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece781 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨461794883666, 500277790638⟩ ⟨0, 0⟩ broadPiece782 broadPiece783
private theorem broadPiece785 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece786 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece784 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨500277790638, 538760697610⟩ ⟨0, 0⟩ broadPiece785 broadPiece786
private theorem broadPiece780 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (500277790638) (538760697610) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece781 broadPiece784
private theorem broadPiece787 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece779 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨461794883666, 538760697610⟩ ⟨0, 0⟩ broadPiece780 broadPiece787
private theorem broadPiece791 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece792 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece790 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨538760697610, 577243604582⟩ ⟨0, 0⟩ broadPiece791 broadPiece792
private theorem broadPiece794 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece795 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece793 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨577243604582, 615726511555⟩ ⟨0, 0⟩ broadPiece794 broadPiece795
private theorem broadPiece789 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (577243604582) (615726511555) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece790 broadPiece793
private theorem broadPiece796 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece788 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨538760697610, 615726511555⟩ ⟨0, 0⟩ broadPiece789 broadPiece796
theorem broadPiece778 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (538760697610) (615726511555) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece779 broadPiece788

end Tridisk.Certificates.TriangleDerivativeChecks
