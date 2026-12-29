import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1482 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1483 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1481 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩ broadPiece1482 broadPiece1483
private theorem broadPiece1485 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1486 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1484 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩ broadPiece1485 broadPiece1486
private theorem broadPiece1480 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1000555581276) (1077521395221) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece1481 broadPiece1484
private theorem broadPiece1487 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1479 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩ broadPiece1480 broadPiece1487
private theorem broadPiece1491 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1492 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1490 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩ broadPiece1491 broadPiece1492
private theorem broadPiece1494 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1495 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1493 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩ broadPiece1494 broadPiece1495
private theorem broadPiece1489 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1154487209165) (1231453023110) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece1490 broadPiece1493
private theorem broadPiece1496 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1488 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩ broadPiece1489 broadPiece1496
theorem broadPiece1478 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1077521395221) (1231453023110) ⟨-263882790667, -105553116267⟩ ⟨0, 0⟩ broadPiece1479 broadPiece1488

end Tridisk.Certificates.TriangleDerivativeChecks
