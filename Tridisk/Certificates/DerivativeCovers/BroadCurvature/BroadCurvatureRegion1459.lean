import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1463 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1464 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1462 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩ broadPiece1463 broadPiece1464
private theorem broadPiece1466 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1467 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1465 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩ broadPiece1466 broadPiece1467
private theorem broadPiece1461 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1116004302193) (1154487209165) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1462 broadPiece1465
private theorem broadPiece1468 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1460 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩ broadPiece1461 broadPiece1468
private theorem broadPiece1472 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1473 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1471 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩ broadPiece1472 broadPiece1473
private theorem broadPiece1475 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1476 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1474 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩ broadPiece1475 broadPiece1476
private theorem broadPiece1470 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1192970116137) (1231453023110) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1471 broadPiece1474
private theorem broadPiece1477 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1469 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩ broadPiece1470 broadPiece1477
theorem broadPiece1459 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1154487209165) (1231453023110) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece1460 broadPiece1469

end Tridisk.Certificates.TriangleDerivativeChecks
