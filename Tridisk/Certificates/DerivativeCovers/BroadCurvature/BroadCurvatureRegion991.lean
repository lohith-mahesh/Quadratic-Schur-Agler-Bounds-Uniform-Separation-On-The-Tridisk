import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece995 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece996 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece994 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨615726511555, 654209418527⟩ ⟨0, 0⟩ broadPiece995 broadPiece996
private theorem broadPiece998 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece999 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece997 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨654209418527, 692692325499⟩ ⟨0, 0⟩ broadPiece998 broadPiece999
private theorem broadPiece993 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (654209418527) (692692325499) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece994 broadPiece997
private theorem broadPiece1000 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece992 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨615726511555, 692692325499⟩ ⟨0, 0⟩ broadPiece993 broadPiece1000
private theorem broadPiece1004 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1005 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1003 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨692692325499, 731175232471⟩ ⟨0, 0⟩ broadPiece1004 broadPiece1005
private theorem broadPiece1007 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1008 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1006 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨731175232471, 769658139443⟩ ⟨0, 0⟩ broadPiece1007 broadPiece1008
private theorem broadPiece1002 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (731175232471) (769658139443) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece1003 broadPiece1006
private theorem broadPiece1009 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1001 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨692692325499, 769658139443⟩ ⟨0, 0⟩ broadPiece1002 broadPiece1009
theorem broadPiece991 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (692692325499) (769658139443) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece992 broadPiece1001

end Tridisk.Certificates.TriangleDerivativeChecks
