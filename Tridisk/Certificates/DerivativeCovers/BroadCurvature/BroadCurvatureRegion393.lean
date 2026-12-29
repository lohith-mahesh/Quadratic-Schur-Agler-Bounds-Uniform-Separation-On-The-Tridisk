import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece397 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece398 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece396 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨153931627888, 192414534860⟩ ⟨0, 0⟩ broadPiece397 broadPiece398
private theorem broadPiece400 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece401 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece399 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨192414534860, 230897441832⟩ ⟨0, 0⟩ broadPiece400 broadPiece401
private theorem broadPiece395 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (192414534860) (230897441832) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece396 broadPiece399
private theorem broadPiece402 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece394 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨153931627888, 230897441832⟩ ⟨0, 0⟩ broadPiece395 broadPiece402
private theorem broadPiece406 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece407 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece405 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨230897441832, 269380348804⟩ ⟨0, 0⟩ broadPiece406 broadPiece407
private theorem broadPiece409 : HasBounds .broadCurvature (RectB ⟨-343047627867, -323256418567⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece410 : HasBounds .broadCurvature (RectB ⟨-323256418567, -303465209267⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece408 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-323256418567) (-303465209267) ⟨269380348804, 307863255777⟩ ⟨0, 0⟩ broadPiece409 broadPiece410
private theorem broadPiece404 : HasBounds .broadCurvature (RectB ⟨-343047627867, -303465209267⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (269380348804) (307863255777) ⟨-343047627867, -303465209267⟩ ⟨0, 0⟩ broadPiece405 broadPiece408
private theorem broadPiece411 : HasBounds .broadCurvature (RectB ⟨-303465209267, -263882790667⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece403 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-343047627867) (-303465209267) (-263882790667) ⟨230897441832, 307863255777⟩ ⟨0, 0⟩ broadPiece404 broadPiece411
theorem broadPiece393 : HasBounds .broadCurvature (RectB ⟨-343047627867, -263882790667⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (230897441832) (307863255777) ⟨-343047627867, -263882790667⟩ ⟨0, 0⟩ broadPiece394 broadPiece403

end Tridisk.Certificates.TriangleDerivativeChecks
