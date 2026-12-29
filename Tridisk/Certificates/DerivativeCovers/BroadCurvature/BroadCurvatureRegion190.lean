import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece194 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece195 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece193 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨0, 38482906972⟩ ⟨0, 0⟩ broadPiece194 broadPiece195
private theorem broadPiece197 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece198 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece196 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨38482906972, 76965813944⟩ ⟨0, 0⟩ broadPiece197 broadPiece198
private theorem broadPiece192 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (38482906972) (76965813944) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece193 broadPiece196
private theorem broadPiece199 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece191 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨0, 76965813944⟩ ⟨0, 0⟩ broadPiece192 broadPiece199
private theorem broadPiece203 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece204 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece202 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨76965813944, 115448720916⟩ ⟨0, 0⟩ broadPiece203 broadPiece204
private theorem broadPiece206 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece207 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece205 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨115448720916, 153931627888⟩ ⟨0, 0⟩ broadPiece206 broadPiece207
private theorem broadPiece201 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (76965813944) (115448720916) (153931627888) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece202 broadPiece205
private theorem broadPiece208 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece200 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨76965813944, 153931627888⟩ ⟨0, 0⟩ broadPiece201 broadPiece208
theorem broadPiece190 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (76965813944) (153931627888) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece191 broadPiece200

end Tridisk.Certificates.TriangleDerivativeChecks
