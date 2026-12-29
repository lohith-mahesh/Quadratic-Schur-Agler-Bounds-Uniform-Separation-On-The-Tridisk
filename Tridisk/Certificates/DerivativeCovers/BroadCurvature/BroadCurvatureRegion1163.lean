import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1167 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1168 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1166 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨615726511555, 692692325499⟩ ⟨0, 0⟩ broadPiece1167 broadPiece1168
private theorem broadPiece1170 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1171 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1169 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨692692325499, 769658139443⟩ ⟨0, 0⟩ broadPiece1170 broadPiece1171
private theorem broadPiece1165 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (692692325499) (769658139443) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece1166 broadPiece1169
private theorem broadPiece1172 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1164 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨615726511555, 769658139443⟩ ⟨0, 0⟩ broadPiece1165 broadPiece1172
private theorem broadPiece1176 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1177 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1175 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨769658139443, 846623953387⟩ ⟨0, 0⟩ broadPiece1176 broadPiece1177
private theorem broadPiece1179 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1180 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1178 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨846623953387, 923589767332⟩ ⟨0, 0⟩ broadPiece1179 broadPiece1180
private theorem broadPiece1174 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (846623953387) (923589767332) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece1175 broadPiece1178
private theorem broadPiece1181 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1173 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨769658139443, 923589767332⟩ ⟨0, 0⟩ broadPiece1174 broadPiece1181
theorem broadPiece1163 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (769658139443) (923589767332) ⟨-263882790667, -105553116267⟩ ⟨0, 0⟩ broadPiece1164 broadPiece1173

end Tridisk.Certificates.TriangleDerivativeChecks
