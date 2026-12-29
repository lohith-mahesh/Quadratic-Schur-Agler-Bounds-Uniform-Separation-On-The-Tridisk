import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1316 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1317 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1315 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨923589767332, 962072674304⟩ ⟨0, 0⟩ broadPiece1316 broadPiece1317
private theorem broadPiece1319 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1320 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1318 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩ broadPiece1319 broadPiece1320
private theorem broadPiece1314 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (962072674304) (1000555581276) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1315 broadPiece1318
private theorem broadPiece1321 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1313 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩ broadPiece1314 broadPiece1321
private theorem broadPiece1325 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1326 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1324 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩ broadPiece1325 broadPiece1326
private theorem broadPiece1328 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1329 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1327 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩ broadPiece1328 broadPiece1329
private theorem broadPiece1323 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1039038488248) (1077521395221) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1324 broadPiece1327
private theorem broadPiece1330 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1322 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩ broadPiece1323 broadPiece1330
theorem broadPiece1312 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1000555581276) (1077521395221) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece1313 broadPiece1322

end Tridisk.Certificates.TriangleDerivativeChecks
