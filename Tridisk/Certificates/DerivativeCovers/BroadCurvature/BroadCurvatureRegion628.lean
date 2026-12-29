import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece635 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨461794883666, 471415610409⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece636 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨461794883666, 471415610409⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece634 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨461794883666, 471415610409⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨461794883666, 471415610409⟩ ⟨0, 0⟩ broadPiece635 broadPiece636
private theorem broadPiece638 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨471415610409, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece639 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨471415610409, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece637 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨471415610409, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨471415610409, 481036337152⟩ ⟨0, 0⟩ broadPiece638 broadPiece639
private theorem broadPiece633 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (471415610409) (481036337152) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece634 broadPiece637
private theorem broadPiece641 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨461794883666, 471415610409⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece642 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨471415610409, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece640 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (471415610409) (481036337152) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece641 broadPiece642
private theorem broadPiece632 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨461794883666, 481036337152⟩ ⟨0, 0⟩ broadPiece633 broadPiece640
private theorem broadPiece646 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨481036337152, 490657063895⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece647 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨481036337152, 490657063895⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece645 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨481036337152, 490657063895⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨481036337152, 490657063895⟩ ⟨0, 0⟩ broadPiece646 broadPiece647
private theorem broadPiece649 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨490657063895, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece650 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨490657063895, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece648 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨490657063895, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨490657063895, 500277790638⟩ ⟨0, 0⟩ broadPiece649 broadPiece650
private theorem broadPiece644 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (481036337152) (490657063895) (500277790638) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece645 broadPiece648
private theorem broadPiece652 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨481036337152, 490657063895⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece653 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨490657063895, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece651 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (481036337152) (490657063895) (500277790638) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece652 broadPiece653
private theorem broadPiece643 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨481036337152, 500277790638⟩ ⟨0, 0⟩ broadPiece644 broadPiece651
private theorem broadPiece631 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (481036337152) (500277790638) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece632 broadPiece643
private theorem broadPiece656 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece657 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece655 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨461794883666, 481036337152⟩ ⟨0, 0⟩ broadPiece656 broadPiece657
private theorem broadPiece659 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece660 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece658 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨481036337152, 500277790638⟩ ⟨0, 0⟩ broadPiece659 broadPiece660
private theorem broadPiece654 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (481036337152) (500277790638) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece655 broadPiece658
private theorem broadPiece630 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨461794883666, 500277790638⟩ ⟨0, 0⟩ broadPiece631 broadPiece654
private theorem broadPiece666 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨500277790638, 509898517381⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece667 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨500277790638, 509898517381⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece665 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨500277790638, 509898517381⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨500277790638, 509898517381⟩ ⟨0, 0⟩ broadPiece666 broadPiece667
private theorem broadPiece669 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨509898517381, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece670 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨509898517381, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece668 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨509898517381, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨509898517381, 519519244124⟩ ⟨0, 0⟩ broadPiece669 broadPiece670
private theorem broadPiece664 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (500277790638) (509898517381) (519519244124) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece665 broadPiece668
private theorem broadPiece672 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨500277790638, 509898517381⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece673 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨509898517381, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece671 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (500277790638) (509898517381) (519519244124) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece672 broadPiece673
private theorem broadPiece663 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨500277790638, 519519244124⟩ ⟨0, 0⟩ broadPiece664 broadPiece671
private theorem broadPiece677 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨519519244124, 529139970867⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece678 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨519519244124, 529139970867⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece676 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨519519244124, 529139970867⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨519519244124, 529139970867⟩ ⟨0, 0⟩ broadPiece677 broadPiece678
private theorem broadPiece680 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨529139970867, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece681 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨529139970867, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece679 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨529139970867, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨529139970867, 538760697610⟩ ⟨0, 0⟩ broadPiece680 broadPiece681
private theorem broadPiece675 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (519519244124) (529139970867) (538760697610) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece676 broadPiece679
private theorem broadPiece683 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨519519244124, 529139970867⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece684 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨529139970867, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece682 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (519519244124) (529139970867) (538760697610) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece683 broadPiece684
private theorem broadPiece674 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨519519244124, 538760697610⟩ ⟨0, 0⟩ broadPiece675 broadPiece682
private theorem broadPiece662 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (500277790638) (519519244124) (538760697610) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece663 broadPiece674
private theorem broadPiece687 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece688 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece686 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨500277790638, 519519244124⟩ ⟨0, 0⟩ broadPiece687 broadPiece688
private theorem broadPiece690 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece691 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece689 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨519519244124, 538760697610⟩ ⟨0, 0⟩ broadPiece690 broadPiece691
private theorem broadPiece685 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (500277790638) (519519244124) (538760697610) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece686 broadPiece689
private theorem broadPiece661 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨500277790638, 538760697610⟩ ⟨0, 0⟩ broadPiece662 broadPiece685
private theorem broadPiece629 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (500277790638) (538760697610) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece630 broadPiece661
private theorem broadPiece695 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece696 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece694 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (481036337152) (500277790638) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece695 broadPiece696
private theorem broadPiece697 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece693 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨461794883666, 500277790638⟩ ⟨0, 0⟩ broadPiece694 broadPiece697
private theorem broadPiece700 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece701 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece699 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (500277790638) (519519244124) (538760697610) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece700 broadPiece701
private theorem broadPiece702 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece698 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨500277790638, 538760697610⟩ ⟨0, 0⟩ broadPiece699 broadPiece702
private theorem broadPiece692 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (500277790638) (538760697610) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece693 broadPiece698
theorem broadPiece628 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨461794883666, 538760697610⟩ ⟨0, 0⟩ broadPiece629 broadPiece692

end Tridisk.Certificates.TriangleDerivativeChecks
