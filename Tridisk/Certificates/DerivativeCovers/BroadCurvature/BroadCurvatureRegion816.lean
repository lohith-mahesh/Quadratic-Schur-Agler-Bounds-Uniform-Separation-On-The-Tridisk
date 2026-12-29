import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece820 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece821 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece819 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨0, 153931627888⟩ ⟨0, 0⟩ broadPiece820 broadPiece821
private theorem broadPiece823 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece824 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece822 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨153931627888, 307863255777⟩ ⟨0, 0⟩ broadPiece823 broadPiece824
private theorem broadPiece818 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (153931627888) (307863255777) ⟨-105553116267, 52776558133⟩ ⟨0, 0⟩ broadPiece819 broadPiece822
private theorem broadPiece825 : HasBounds .broadCurvature (RectB ⟨52776558133, 211106232533⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece817 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (52776558133) (211106232533) ⟨0, 307863255777⟩ ⟨0, 0⟩ broadPiece818 broadPiece825
private theorem broadPiece829 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece830 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece828 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨307863255777, 461794883666⟩ ⟨0, 0⟩ broadPiece829 broadPiece830
private theorem broadPiece832 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece833 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece831 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨461794883666, 615726511555⟩ ⟨0, 0⟩ broadPiece832 broadPiece833
private theorem broadPiece827 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (461794883666) (615726511555) ⟨-105553116267, 52776558133⟩ ⟨0, 0⟩ broadPiece828 broadPiece831
private theorem broadPiece834 : HasBounds .broadCurvature (RectB ⟨52776558133, 211106232533⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece826 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (52776558133) (211106232533) ⟨307863255777, 615726511555⟩ ⟨0, 0⟩ broadPiece827 broadPiece834
theorem broadPiece816 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨0, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (307863255777) (615726511555) ⟨-105553116267, 211106232533⟩ ⟨0, 0⟩ broadPiece817 broadPiece826

end Tridisk.Certificates.TriangleDerivativeChecks
