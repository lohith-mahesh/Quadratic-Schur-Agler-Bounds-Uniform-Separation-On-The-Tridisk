import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion8
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion99
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion190
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion211
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion302
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion393
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion412
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion435
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion526
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion607
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion628
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion703
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion778
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion797
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion816
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion841
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion916
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion991
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1012
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1081
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1144
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1163
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1185
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1312
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1332
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1459
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1478
import Tridisk.Certificates.DerivativeCovers.BroadCurvature.BroadCurvatureRegion1497

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece7 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (76965813944) (153931627888) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece8 broadPiece99
private theorem broadPiece6 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨0, 153931627888⟩ ⟨0, 0⟩ broadPiece7 broadPiece190
private theorem broadPiece210 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (230897441832) (307863255777) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece211 broadPiece302
private theorem broadPiece209 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨153931627888, 307863255777⟩ ⟨0, 0⟩ broadPiece210 broadPiece393
private theorem broadPiece5 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (153931627888) (307863255777) ⟨-422212465066, -263882790667⟩ ⟨0, 0⟩ broadPiece6 broadPiece209
private theorem broadPiece4 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-263882790667) (-105553116267) ⟨0, 307863255777⟩ ⟨0, 0⟩ broadPiece5 broadPiece412
private theorem broadPiece434 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (384829069721) (461794883666) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece435 broadPiece526
private theorem broadPiece433 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨307863255777, 461794883666⟩ ⟨0, 0⟩ broadPiece434 broadPiece607
private theorem broadPiece627 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (461794883666) (538760697610) (615726511555) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece628 broadPiece703
private theorem broadPiece626 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨461794883666, 615726511555⟩ ⟨0, 0⟩ broadPiece627 broadPiece778
private theorem broadPiece432 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (307863255777) (461794883666) (615726511555) ⟨-422212465066, -263882790667⟩ ⟨0, 0⟩ broadPiece433 broadPiece626
private theorem broadPiece431 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-263882790667) (-105553116267) ⟨307863255777, 615726511555⟩ ⟨0, 0⟩ broadPiece432 broadPiece797
private theorem broadPiece3 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨0, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (307863255777) (615726511555) ⟨-422212465066, -105553116267⟩ ⟨0, 0⟩ broadPiece4 broadPiece431
private theorem broadPiece2 : HasBounds .broadCurvature (RectB ⟨-422212465066, 211106232533⟩ ⟨0, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-105553116267) (211106232533) ⟨0, 615726511555⟩ ⟨0, 0⟩ broadPiece3 broadPiece816
private theorem broadPiece840 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (692692325499) (769658139443) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece841 broadPiece916
private theorem broadPiece839 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨615726511555, 769658139443⟩ ⟨0, 0⟩ broadPiece840 broadPiece991
private theorem broadPiece1011 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (846623953387) (923589767332) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece1012 broadPiece1081
private theorem broadPiece1010 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨769658139443, 923589767332⟩ ⟨0, 0⟩ broadPiece1011 broadPiece1144
private theorem broadPiece838 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (769658139443) (923589767332) ⟨-422212465066, -263882790667⟩ ⟨0, 0⟩ broadPiece839 broadPiece1010
private theorem broadPiece837 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-263882790667) (-105553116267) ⟨615726511555, 923589767332⟩ ⟨0, 0⟩ broadPiece838 broadPiece1163
private theorem broadPiece1184 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩ broadPiece1185 broadPiece1312
private theorem broadPiece1331 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-343047627867) (-263882790667) ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩ broadPiece1332 broadPiece1459
private theorem broadPiece1183 : HasBounds .broadCurvature (RectB ⟨-422212465066, -263882790667⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1077521395221) (1231453023110) ⟨-422212465066, -263882790667⟩ ⟨0, 0⟩ broadPiece1184 broadPiece1331
private theorem broadPiece1182 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-263882790667) (-105553116267) ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩ broadPiece1183 broadPiece1478
private theorem broadPiece836 : HasBounds .broadCurvature (RectB ⟨-422212465066, -105553116267⟩ ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (615726511555) (923589767332) (1231453023110) ⟨-422212465066, -105553116267⟩ ⟨0, 0⟩ broadPiece837 broadPiece1182
private theorem broadPiece835 : HasBounds .broadCurvature (RectB ⟨-422212465066, 211106232533⟩ ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-105553116267) (211106232533) ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩ broadPiece836 broadPiece1497
private theorem broadPiece1 : HasBounds .broadCurvature (RectB ⟨-422212465066, 211106232533⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (615726511555) (1231453023110) ⟨-422212465066, 211106232533⟩ ⟨0, 0⟩ broadPiece2 broadPiece835

theorem broadKernelBound : HasBounds .broadCurvature (initialBox .broadCurvature) := by
  have h : initialBox .broadCurvature = (RectB ⟨-422212465066, 211106232533⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact broadPiece1

end Tridisk.Certificates.TriangleDerivativeChecks
