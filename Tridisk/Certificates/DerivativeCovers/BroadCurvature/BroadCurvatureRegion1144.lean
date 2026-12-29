import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1148 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1149 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1147 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨769658139443, 808141046415⟩ ⟨0, 0⟩ broadPiece1148 broadPiece1149
private theorem broadPiece1151 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1152 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1150 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨808141046415, 846623953387⟩ ⟨0, 0⟩ broadPiece1151 broadPiece1152
private theorem broadPiece1146 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (808141046415) (846623953387) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1147 broadPiece1150
private theorem broadPiece1153 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1145 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨769658139443, 846623953387⟩ ⟨0, 0⟩ broadPiece1146 broadPiece1153
private theorem broadPiece1157 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1158 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1156 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨846623953387, 885106860359⟩ ⟨0, 0⟩ broadPiece1157 broadPiece1158
private theorem broadPiece1160 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1161 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1159 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨885106860359, 923589767332⟩ ⟨0, 0⟩ broadPiece1160 broadPiece1161
private theorem broadPiece1155 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (885106860359) (923589767332) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1156 broadPiece1159
private theorem broadPiece1162 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1154 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨846623953387, 923589767332⟩ ⟨0, 0⟩ broadPiece1155 broadPiece1162
theorem broadPiece1144 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (846623953387) (923589767332) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece1145 broadPiece1154

end Tridisk.Certificates.TriangleDerivativeChecks
