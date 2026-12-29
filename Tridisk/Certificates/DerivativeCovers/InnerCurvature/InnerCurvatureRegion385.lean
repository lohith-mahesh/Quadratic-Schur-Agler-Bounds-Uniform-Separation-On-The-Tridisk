import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem innerPiece393 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece394 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece392 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨923589767332, 942831220818⟩ ⟨0, 0⟩ innerPiece393 innerPiece394
private theorem innerPiece396 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece397 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece395 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨942831220818, 962072674304⟩ ⟨0, 0⟩ innerPiece396 innerPiece397
private theorem innerPiece391 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (942831220818) (962072674304) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece392 innerPiece395
private theorem innerPiece398 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece390 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨923589767332, 962072674304⟩ ⟨0, 0⟩ innerPiece391 innerPiece398
private theorem innerPiece402 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece403 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece401 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨962072674304, 981314127790⟩ ⟨0, 0⟩ innerPiece402 innerPiece403
private theorem innerPiece405 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece406 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece404 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩ innerPiece405 innerPiece406
private theorem innerPiece400 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (962072674304) (981314127790) (1000555581276) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece401 innerPiece404
private theorem innerPiece407 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece399 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩ innerPiece400 innerPiece407
private theorem innerPiece389 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (962072674304) (1000555581276) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece390 innerPiece399
private theorem innerPiece410 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece411 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece409 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨923589767332, 962072674304⟩ ⟨0, 0⟩ innerPiece410 innerPiece411
private theorem innerPiece413 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece414 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece412 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩ innerPiece413 innerPiece414
private theorem innerPiece408 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (962072674304) (1000555581276) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece409 innerPiece412
private theorem innerPiece388 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩ innerPiece389 innerPiece408
private theorem innerPiece420 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece421 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece419 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩ innerPiece420 innerPiece421
private theorem innerPiece423 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece424 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece422 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩ innerPiece423 innerPiece424
private theorem innerPiece418 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1000555581276) (1019797034762) (1039038488248) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece419 innerPiece422
private theorem innerPiece425 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece417 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩ innerPiece418 innerPiece425
private theorem innerPiece429 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece430 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece428 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩ innerPiece429 innerPiece430
private theorem innerPiece432 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece433 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece431 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩ innerPiece432 innerPiece433
private theorem innerPiece427 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1039038488248) (1058279941734) (1077521395221) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece428 innerPiece431
private theorem innerPiece434 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece426 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩ innerPiece427 innerPiece434
private theorem innerPiece416 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1000555581276) (1039038488248) (1077521395221) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece417 innerPiece426
private theorem innerPiece437 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece438 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece436 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩ innerPiece437 innerPiece438
private theorem innerPiece440 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece441 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece439 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩ innerPiece440 innerPiece441
private theorem innerPiece435 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1000555581276) (1039038488248) (1077521395221) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece436 innerPiece439
private theorem innerPiece415 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩ innerPiece416 innerPiece435
private theorem innerPiece387 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (1000555581276) (1077521395221) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece388 innerPiece415
private theorem innerPiece444 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece445 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece443 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩ innerPiece444 innerPiece445
private theorem innerPiece447 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece448 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece446 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩ innerPiece447 innerPiece448
private theorem innerPiece442 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (1000555581276) (1077521395221) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece443 innerPiece446
private theorem innerPiece386 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩ innerPiece387 innerPiece442
private theorem innerPiece456 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece457 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece455 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩ innerPiece456 innerPiece457
private theorem innerPiece459 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece460 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece458 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩ innerPiece459 innerPiece460
private theorem innerPiece454 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1077521395221) (1096762848707) (1116004302193) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece455 innerPiece458
private theorem innerPiece461 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece453 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩ innerPiece454 innerPiece461
private theorem innerPiece465 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece466 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece464 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩ innerPiece465 innerPiece466
private theorem innerPiece467 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece463 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1116004302193) (1135245755679) (1154487209165) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece464 innerPiece467
private theorem innerPiece468 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece462 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩ innerPiece463 innerPiece468
private theorem innerPiece452 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1077521395221) (1116004302193) (1154487209165) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece453 innerPiece462
private theorem innerPiece471 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece472 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece470 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩ innerPiece471 innerPiece472
private theorem innerPiece474 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece475 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece473 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩ innerPiece474 innerPiece475
private theorem innerPiece469 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1077521395221) (1116004302193) (1154487209165) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece470 innerPiece473
private theorem innerPiece451 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩ innerPiece452 innerPiece469
private theorem innerPiece480 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece481 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece479 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1154487209165) (1173728662651) (1192970116137) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece480 innerPiece481
private theorem innerPiece482 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece478 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩ innerPiece479 innerPiece482
private theorem innerPiece485 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece486 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece484 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1192970116137) (1212211569623) (1231453023110) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece485 innerPiece486
private theorem innerPiece487 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece483 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩ innerPiece484 innerPiece487
private theorem innerPiece477 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1154487209165) (1192970116137) (1231453023110) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece478 innerPiece483
private theorem innerPiece490 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece491 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece489 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩ innerPiece490 innerPiece491
private theorem innerPiece493 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece494 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece492 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩ innerPiece493 innerPiece494
private theorem innerPiece488 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1154487209165) (1192970116137) (1231453023110) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece489 innerPiece492
private theorem innerPiece476 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩ innerPiece477 innerPiece488
private theorem innerPiece450 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1077521395221) (1154487209165) (1231453023110) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece451 innerPiece476
private theorem innerPiece497 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece498 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece496 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩ innerPiece497 innerPiece498
private theorem innerPiece500 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece501 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece499 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩ innerPiece500 innerPiece501
private theorem innerPiece495 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (1077521395221) (1154487209165) (1231453023110) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece496 innerPiece499
private theorem innerPiece449 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩ innerPiece450 innerPiece495
theorem innerPiece385 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (923589767332) (1077521395221) (1231453023110) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece386 innerPiece449

end Tridisk.Certificates.TriangleDerivativeChecks
