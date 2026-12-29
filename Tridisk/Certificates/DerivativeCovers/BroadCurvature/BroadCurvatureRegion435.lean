import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece442 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece443 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece441 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨307863255777, 317483982520⟩ ⟨0, 0⟩ broadPiece442 broadPiece443
private theorem broadPiece445 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece446 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece444 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨317483982520, 327104709263⟩ ⟨0, 0⟩ broadPiece445 broadPiece446
private theorem broadPiece440 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (317483982520) (327104709263) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece441 broadPiece444
private theorem broadPiece449 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece450 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece448 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨307863255777, 317483982520⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨307863255777, 317483982520⟩ ⟨0, 0⟩ broadPiece449 broadPiece450
private theorem broadPiece452 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece453 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece451 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨317483982520, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨317483982520, 327104709263⟩ ⟨0, 0⟩ broadPiece452 broadPiece453
private theorem broadPiece447 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (317483982520) (327104709263) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece448 broadPiece451
private theorem broadPiece439 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨307863255777, 327104709263⟩ ⟨0, 0⟩ broadPiece440 broadPiece447
private theorem broadPiece457 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece458 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece456 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨327104709263, 336725436006⟩ ⟨0, 0⟩ broadPiece457 broadPiece458
private theorem broadPiece460 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece461 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece459 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨336725436006, 346346162749⟩ ⟨0, 0⟩ broadPiece460 broadPiece461
private theorem broadPiece455 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (327104709263) (336725436006) (346346162749) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece456 broadPiece459
private theorem broadPiece464 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece465 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece463 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨327104709263, 336725436006⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨327104709263, 336725436006⟩ ⟨0, 0⟩ broadPiece464 broadPiece465
private theorem broadPiece467 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece468 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece466 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨336725436006, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨336725436006, 346346162749⟩ ⟨0, 0⟩ broadPiece467 broadPiece468
private theorem broadPiece462 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (327104709263) (336725436006) (346346162749) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece463 broadPiece466
private theorem broadPiece454 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨327104709263, 346346162749⟩ ⟨0, 0⟩ broadPiece455 broadPiece462
private theorem broadPiece438 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (327104709263) (346346162749) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece439 broadPiece454
private theorem broadPiece471 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece472 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece470 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨307863255777, 327104709263⟩ ⟨0, 0⟩ broadPiece471 broadPiece472
private theorem broadPiece474 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece475 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece473 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨327104709263, 346346162749⟩ ⟨0, 0⟩ broadPiece474 broadPiece475
private theorem broadPiece469 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (327104709263) (346346162749) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece470 broadPiece473
private theorem broadPiece437 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨307863255777, 346346162749⟩ ⟨0, 0⟩ broadPiece438 broadPiece469
private theorem broadPiece481 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece482 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece480 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨346346162749, 355966889492⟩ ⟨0, 0⟩ broadPiece481 broadPiece482
private theorem broadPiece484 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece485 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece483 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨355966889492, 365587616235⟩ ⟨0, 0⟩ broadPiece484 broadPiece485
private theorem broadPiece479 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (346346162749) (355966889492) (365587616235) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece480 broadPiece483
private theorem broadPiece488 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece489 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece487 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨346346162749, 355966889492⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨346346162749, 355966889492⟩ ⟨0, 0⟩ broadPiece488 broadPiece489
private theorem broadPiece491 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece492 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece490 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨355966889492, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨355966889492, 365587616235⟩ ⟨0, 0⟩ broadPiece491 broadPiece492
private theorem broadPiece486 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (346346162749) (355966889492) (365587616235) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece487 broadPiece490
private theorem broadPiece478 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨346346162749, 365587616235⟩ ⟨0, 0⟩ broadPiece479 broadPiece486
private theorem broadPiece496 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece497 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece495 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨365587616235, 375208342978⟩ ⟨0, 0⟩ broadPiece496 broadPiece497
private theorem broadPiece499 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece500 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece498 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨375208342978, 384829069721⟩ ⟨0, 0⟩ broadPiece499 broadPiece500
private theorem broadPiece494 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (365587616235) (375208342978) (384829069721) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece495 broadPiece498
private theorem broadPiece503 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece504 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece502 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨365587616235, 375208342978⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨365587616235, 375208342978⟩ ⟨0, 0⟩ broadPiece503 broadPiece504
private theorem broadPiece506 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece507 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece505 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨375208342978, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨375208342978, 384829069721⟩ ⟨0, 0⟩ broadPiece506 broadPiece507
private theorem broadPiece501 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (365587616235) (375208342978) (384829069721) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece502 broadPiece505
private theorem broadPiece493 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨365587616235, 384829069721⟩ ⟨0, 0⟩ broadPiece494 broadPiece501
private theorem broadPiece477 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (346346162749) (365587616235) (384829069721) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece478 broadPiece493
private theorem broadPiece510 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece511 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece509 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨346346162749, 365587616235⟩ ⟨0, 0⟩ broadPiece510 broadPiece511
private theorem broadPiece513 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece514 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece512 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨365587616235, 384829069721⟩ ⟨0, 0⟩ broadPiece513 broadPiece514
private theorem broadPiece508 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (346346162749) (365587616235) (384829069721) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece509 broadPiece512
private theorem broadPiece476 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨346346162749, 384829069721⟩ ⟨0, 0⟩ broadPiece477 broadPiece508
private theorem broadPiece436 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (346346162749) (384829069721) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece437 broadPiece476
private theorem broadPiece518 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece519 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece517 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (327104709263) (346346162749) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece518 broadPiece519
private theorem broadPiece520 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece516 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨307863255777, 346346162749⟩ ⟨0, 0⟩ broadPiece517 broadPiece520
private theorem broadPiece523 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece524 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece522 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (346346162749) (365587616235) (384829069721) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece523 broadPiece524
private theorem broadPiece525 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece521 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨346346162749, 384829069721⟩ ⟨0, 0⟩ broadPiece522 broadPiece525
private theorem broadPiece515 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (346346162749) (384829069721) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece516 broadPiece521
theorem broadPiece435 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨307863255777, 384829069721⟩ ⟨0, 0⟩ broadPiece436 broadPiece515

end Tridisk.Certificates.TriangleDerivativeChecks
