import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece710 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨538760697610, 548381424353⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece711 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨538760697610, 548381424353⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece709 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨538760697610, 548381424353⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨538760697610, 548381424353⟩ ⟨0, 0⟩ broadPiece710 broadPiece711
private theorem broadPiece713 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨548381424353, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece714 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨548381424353, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece712 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨548381424353, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨548381424353, 558002151096⟩ ⟨0, 0⟩ broadPiece713 broadPiece714
private theorem broadPiece708 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (548381424353) (558002151096) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece709 broadPiece712
private theorem broadPiece716 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨538760697610, 548381424353⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece717 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨548381424353, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece715 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (548381424353) (558002151096) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece716 broadPiece717
private theorem broadPiece707 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨538760697610, 558002151096⟩ ⟨0, 0⟩ broadPiece708 broadPiece715
private theorem broadPiece721 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨558002151096, 567622877839⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece722 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨558002151096, 567622877839⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece720 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨558002151096, 567622877839⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨558002151096, 567622877839⟩ ⟨0, 0⟩ broadPiece721 broadPiece722
private theorem broadPiece724 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨567622877839, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece725 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨567622877839, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece723 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨567622877839, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨567622877839, 577243604582⟩ ⟨0, 0⟩ broadPiece724 broadPiece725
private theorem broadPiece719 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (558002151096) (567622877839) (577243604582) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece720 broadPiece723
private theorem broadPiece727 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨558002151096, 567622877839⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece728 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨567622877839, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece726 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (558002151096) (567622877839) (577243604582) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece727 broadPiece728
private theorem broadPiece718 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨558002151096, 577243604582⟩ ⟨0, 0⟩ broadPiece719 broadPiece726
private theorem broadPiece706 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (558002151096) (577243604582) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece707 broadPiece718
private theorem broadPiece731 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece732 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece730 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨538760697610, 558002151096⟩ ⟨0, 0⟩ broadPiece731 broadPiece732
private theorem broadPiece734 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece735 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece733 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨558002151096, 577243604582⟩ ⟨0, 0⟩ broadPiece734 broadPiece735
private theorem broadPiece729 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (558002151096) (577243604582) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece730 broadPiece733
private theorem broadPiece705 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨538760697610, 577243604582⟩ ⟨0, 0⟩ broadPiece706 broadPiece729
private theorem broadPiece741 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨577243604582, 586864331325⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece742 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨577243604582, 586864331325⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece740 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨577243604582, 586864331325⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨577243604582, 586864331325⟩ ⟨0, 0⟩ broadPiece741 broadPiece742
private theorem broadPiece744 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨586864331325, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece745 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨586864331325, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece743 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨586864331325, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨586864331325, 596485058068⟩ ⟨0, 0⟩ broadPiece744 broadPiece745
private theorem broadPiece739 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (577243604582) (586864331325) (596485058068) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece740 broadPiece743
private theorem broadPiece747 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨577243604582, 586864331325⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece748 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨586864331325, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece746 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (577243604582) (586864331325) (596485058068) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece747 broadPiece748
private theorem broadPiece738 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨577243604582, 596485058068⟩ ⟨0, 0⟩ broadPiece739 broadPiece746
private theorem broadPiece752 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨596485058068, 606105784811⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece753 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨596485058068, 606105784811⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece751 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨596485058068, 606105784811⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨596485058068, 606105784811⟩ ⟨0, 0⟩ broadPiece752 broadPiece753
private theorem broadPiece755 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨606105784811, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece756 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨606105784811, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece754 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨606105784811, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨606105784811, 615726511555⟩ ⟨0, 0⟩ broadPiece755 broadPiece756
private theorem broadPiece750 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (596485058068) (606105784811) (615726511555) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece751 broadPiece754
private theorem broadPiece758 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨596485058068, 606105784811⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece759 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨606105784811, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece757 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (596485058068) (606105784811) (615726511555) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece758 broadPiece759
private theorem broadPiece749 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨596485058068, 615726511555⟩ ⟨0, 0⟩ broadPiece750 broadPiece757
private theorem broadPiece737 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (577243604582) (596485058068) (615726511555) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece738 broadPiece749
private theorem broadPiece762 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece763 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece761 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨577243604582, 596485058068⟩ ⟨0, 0⟩ broadPiece762 broadPiece763
private theorem broadPiece765 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece766 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece764 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨596485058068, 615726511555⟩ ⟨0, 0⟩ broadPiece765 broadPiece766
private theorem broadPiece760 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (577243604582) (596485058068) (615726511555) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece761 broadPiece764
private theorem broadPiece736 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨577243604582, 615726511555⟩ ⟨0, 0⟩ broadPiece737 broadPiece760
private theorem broadPiece704 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (577243604582) (615726511555) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece705 broadPiece736
private theorem broadPiece770 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece771 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece769 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (558002151096) (577243604582) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece770 broadPiece771
private theorem broadPiece772 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece768 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨538760697610, 577243604582⟩ ⟨0, 0⟩ broadPiece769 broadPiece772
private theorem broadPiece775 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece776 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece774 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (577243604582) (596485058068) (615726511555) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece775 broadPiece776
private theorem broadPiece777 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece773 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨577243604582, 615726511555⟩ ⟨0, 0⟩ broadPiece774 broadPiece777
private theorem broadPiece767 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (538760697610) (577243604582) (615726511555) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece768 broadPiece773
theorem broadPiece703 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨538760697610, 615726511555⟩ ⟨0, 0⟩ broadPiece704 broadPiece767

end Tridisk.Certificates.TriangleDerivativeChecks
