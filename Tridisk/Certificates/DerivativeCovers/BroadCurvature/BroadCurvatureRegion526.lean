import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece533 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece534 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece532 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨384829069721, 394449796464⟩ ⟨0, 0⟩ broadPiece533 broadPiece534
private theorem broadPiece536 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece537 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece535 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨394449796464, 404070523207⟩ ⟨0, 0⟩ broadPiece536 broadPiece537
private theorem broadPiece531 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (394449796464) (404070523207) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece532 broadPiece535
private theorem broadPiece540 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece541 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece539 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨384829069721, 394449796464⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨384829069721, 394449796464⟩ ⟨0, 0⟩ broadPiece540 broadPiece541
private theorem broadPiece543 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece544 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece542 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨394449796464, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨394449796464, 404070523207⟩ ⟨0, 0⟩ broadPiece543 broadPiece544
private theorem broadPiece538 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (394449796464) (404070523207) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece539 broadPiece542
private theorem broadPiece530 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨384829069721, 404070523207⟩ ⟨0, 0⟩ broadPiece531 broadPiece538
private theorem broadPiece548 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece549 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece547 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨404070523207, 413691249950⟩ ⟨0, 0⟩ broadPiece548 broadPiece549
private theorem broadPiece551 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨413691249950, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece552 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨413691249950, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece550 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨413691249950, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨413691249950, 423311976693⟩ ⟨0, 0⟩ broadPiece551 broadPiece552
private theorem broadPiece546 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (404070523207) (413691249950) (423311976693) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece547 broadPiece550
private theorem broadPiece555 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece556 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece554 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨404070523207, 413691249950⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨404070523207, 413691249950⟩ ⟨0, 0⟩ broadPiece555 broadPiece556
private theorem broadPiece557 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨413691249950, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece553 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (404070523207) (413691249950) (423311976693) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece554 broadPiece557
private theorem broadPiece545 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨404070523207, 423311976693⟩ ⟨0, 0⟩ broadPiece546 broadPiece553
private theorem broadPiece529 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (404070523207) (423311976693) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece530 broadPiece545
private theorem broadPiece560 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece561 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece559 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨384829069721, 404070523207⟩ ⟨0, 0⟩ broadPiece560 broadPiece561
private theorem broadPiece563 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece564 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece562 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨404070523207, 423311976693⟩ ⟨0, 0⟩ broadPiece563 broadPiece564
private theorem broadPiece558 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (404070523207) (423311976693) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece559 broadPiece562
private theorem broadPiece528 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨384829069721, 423311976693⟩ ⟨0, 0⟩ broadPiece529 broadPiece558
private theorem broadPiece570 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨423311976693, 432932703436⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece571 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨423311976693, 432932703436⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece569 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨423311976693, 432932703436⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨423311976693, 432932703436⟩ ⟨0, 0⟩ broadPiece570 broadPiece571
private theorem broadPiece573 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨432932703436, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece574 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨432932703436, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece572 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨432932703436, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨432932703436, 442553430179⟩ ⟨0, 0⟩ broadPiece573 broadPiece574
private theorem broadPiece568 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (423311976693) (432932703436) (442553430179) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece569 broadPiece572
private theorem broadPiece576 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨423311976693, 432932703436⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece577 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨432932703436, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece575 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (423311976693) (432932703436) (442553430179) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece576 broadPiece577
private theorem broadPiece567 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨423311976693, 442553430179⟩ ⟨0, 0⟩ broadPiece568 broadPiece575
private theorem broadPiece581 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨442553430179, 452174156922⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece582 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨442553430179, 452174156922⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece580 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨442553430179, 452174156922⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨442553430179, 452174156922⟩ ⟨0, 0⟩ broadPiece581 broadPiece582
private theorem broadPiece584 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨452174156922, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece585 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨452174156922, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece583 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨452174156922, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨452174156922, 461794883666⟩ ⟨0, 0⟩ broadPiece584 broadPiece585
private theorem broadPiece579 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (442553430179) (452174156922) (461794883666) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece580 broadPiece583
private theorem broadPiece587 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨442553430179, 452174156922⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece588 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨452174156922, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece586 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (442553430179) (452174156922) (461794883666) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece587 broadPiece588
private theorem broadPiece578 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨442553430179, 461794883666⟩ ⟨0, 0⟩ broadPiece579 broadPiece586
private theorem broadPiece566 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (423311976693) (442553430179) (461794883666) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece567 broadPiece578
private theorem broadPiece591 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece592 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece590 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨423311976693, 442553430179⟩ ⟨0, 0⟩ broadPiece591 broadPiece592
private theorem broadPiece594 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece595 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece593 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨442553430179, 461794883666⟩ ⟨0, 0⟩ broadPiece594 broadPiece595
private theorem broadPiece589 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (423311976693) (442553430179) (461794883666) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece590 broadPiece593
private theorem broadPiece565 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨423311976693, 461794883666⟩ ⟨0, 0⟩ broadPiece566 broadPiece589
private theorem broadPiece527 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (423311976693) (461794883666) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece528 broadPiece565
private theorem broadPiece599 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece600 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece598 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (404070523207) (423311976693) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece599 broadPiece600
private theorem broadPiece601 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece597 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨384829069721, 423311976693⟩ ⟨0, 0⟩ broadPiece598 broadPiece601
private theorem broadPiece604 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece605 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece603 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (423311976693) (442553430179) (461794883666) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece604 broadPiece605
private theorem broadPiece606 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece602 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨423311976693, 461794883666⟩ ⟨0, 0⟩ broadPiece603 broadPiece606
private theorem broadPiece596 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (384829069721) (423311976693) (461794883666) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece597 broadPiece602
theorem broadPiece526 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨384829069721, 461794883666⟩ ⟨0, 0⟩ broadPiece527 broadPiece596

end Tridisk.Certificates.TriangleDerivativeChecks
