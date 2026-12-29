import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1501 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1502 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1500 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨615726511555, 769658139443⟩ ⟨0, 0⟩ broadPiece1501 broadPiece1502
private theorem broadPiece1504 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1505 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1503 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨769658139443, 923589767332⟩ ⟨0, 0⟩ broadPiece1504 broadPiece1505
private theorem broadPiece1499 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (769658139443) (923589767332) ⟨-105553116267, 52776558133⟩ ⟨0, 0⟩ broadPiece1500 broadPiece1503
private theorem broadPiece1506 : HasBounds .broadCurvature (RectB ⟨52776558133, 211106232533⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1498 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (52776558133) (211106232533) ⟨615726511555, 923589767332⟩ ⟨0, 0⟩ broadPiece1499 broadPiece1506
private theorem broadPiece1510 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1511 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1509 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩ broadPiece1510 broadPiece1511
private theorem broadPiece1513 : HasBounds .broadCurvature (RectB ⟨-105553116267, -26388279067⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1514 : HasBounds .broadCurvature (RectB ⟨-26388279067, 52776558133⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1512 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (-26388279067) (52776558133) ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩ broadPiece1513 broadPiece1514
private theorem broadPiece1508 : HasBounds .broadCurvature (RectB ⟨-105553116267, 52776558133⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1077521395221) (1231453023110) ⟨-105553116267, 52776558133⟩ ⟨0, 0⟩ broadPiece1509 broadPiece1512
private theorem broadPiece1515 : HasBounds .broadCurvature (RectB ⟨52776558133, 211106232533⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1507 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-105553116267) (52776558133) (211106232533) ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩ broadPiece1508 broadPiece1515
theorem broadPiece1497 : HasBounds .broadCurvature (RectB ⟨-105553116267, 211106232533⟩ ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (923589767332) (1231453023110) ⟨-105553116267, 211106232533⟩ ⟨0, 0⟩ broadPiece1498 broadPiece1507

end Tridisk.Certificates.TriangleDerivativeChecks
