import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece416 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece417 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece415 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨0, 76965813944⟩ ⟨0, 0⟩ broadPiece416 broadPiece417
private theorem broadPiece419 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece420 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece418 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨76965813944, 153931627888⟩ ⟨0, 0⟩ broadPiece419 broadPiece420
private theorem broadPiece414 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (76965813944) (153931627888) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece415 broadPiece418
private theorem broadPiece421 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece413 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨0, 153931627888⟩ ⟨0, 0⟩ broadPiece414 broadPiece421
private theorem broadPiece425 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece426 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece424 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨153931627888, 230897441832⟩ ⟨0, 0⟩ broadPiece425 broadPiece426
private theorem broadPiece428 : HasBounds .broadCurvature (RectB ⟨-263882790667, -224300372067⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece429 : HasBounds .broadCurvature (RectB ⟨-224300372067, -184717953467⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece427 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-224300372067) (-184717953467) ⟨230897441832, 307863255777⟩ ⟨0, 0⟩ broadPiece428 broadPiece429
private theorem broadPiece423 : HasBounds .broadCurvature (RectB ⟨-263882790667, -184717953467⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (230897441832) (307863255777) ⟨-263882790667, -184717953467⟩ ⟨0, 0⟩ broadPiece424 broadPiece427
private theorem broadPiece430 : HasBounds .broadCurvature (RectB ⟨-184717953467, -105553116267⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece422 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-263882790667) (-184717953467) (-105553116267) ⟨153931627888, 307863255777⟩ ⟨0, 0⟩ broadPiece423 broadPiece430
theorem broadPiece412 : HasBounds .broadCurvature (RectB ⟨-263882790667, -105553116267⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (153931627888) (307863255777) ⟨-263882790667, -105553116267⟩ ⟨0, 0⟩ broadPiece413 broadPiece422

end Tridisk.Certificates.TriangleDerivativeChecks
