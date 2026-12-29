import Tridisk.Certificates.TriangleDerivativeCover

/-! Exact Appendix A.2 interval cover. The kernel checks each leaf. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem mixedPiece6 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece7 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece5 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (19241453486) (38482906972) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece6 mixedPiece7
private theorem mixedPiece9 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece10 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece8 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (38482906972) (57724360458) (76965813944) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece9 mixedPiece10
private theorem mixedPiece4 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (38482906972) (76965813944) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece5 mixedPiece8
private theorem mixedPiece13 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece14 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece12 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (76965813944) (96207267430) (115448720916) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece13 mixedPiece14
private theorem mixedPiece16 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece17 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece15 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (115448720916) (134690174402) (153931627888) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece16 mixedPiece17
private theorem mixedPiece11 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (76965813944) (115448720916) (153931627888) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece12 mixedPiece15
private theorem mixedPiece3 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (76965813944) (153931627888) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece4 mixedPiece11
private theorem mixedPiece21 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece22 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece20 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (153931627888) (173173081374) (192414534860) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece21 mixedPiece22
private theorem mixedPiece24 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece25 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece23 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (192414534860) (211655988346) (230897441832) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece24 mixedPiece25
private theorem mixedPiece19 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (153931627888) (192414534860) (230897441832) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece20 mixedPiece23
private theorem mixedPiece28 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece29 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece27 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (230897441832) (250138895318) (269380348804) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece28 mixedPiece29
private theorem mixedPiece31 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece32 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece30 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (269380348804) (288621802290) (307863255777) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece31 mixedPiece32
private theorem mixedPiece26 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (230897441832) (269380348804) (307863255777) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece27 mixedPiece30
private theorem mixedPiece18 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (153931627888) (230897441832) (307863255777) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece19 mixedPiece26
private theorem mixedPiece2 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (153931627888) (307863255777) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece3 mixedPiece18
private theorem mixedPiece37 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨307863255777, 327104709263⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece38 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨327104709263, 346346162749⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece36 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨307863255777, 346346162749⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (307863255777) (327104709263) (346346162749) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece37 mixedPiece38
private theorem mixedPiece40 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨346346162749, 365587616235⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece41 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨365587616235, 384829069721⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece39 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨346346162749, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (346346162749) (365587616235) (384829069721) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece40 mixedPiece41
private theorem mixedPiece35 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨307863255777, 384829069721⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (307863255777) (346346162749) (384829069721) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece36 mixedPiece39
private theorem mixedPiece44 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨384829069721, 404070523207⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece45 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨404070523207, 423311976693⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece43 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨384829069721, 423311976693⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (384829069721) (404070523207) (423311976693) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece44 mixedPiece45
private theorem mixedPiece47 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨423311976693, 442553430179⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece48 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨442553430179, 461794883666⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece46 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨423311976693, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (423311976693) (442553430179) (461794883666) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece47 mixedPiece48
private theorem mixedPiece42 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨384829069721, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (384829069721) (423311976693) (461794883666) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece43 mixedPiece46
private theorem mixedPiece34 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨307863255777, 461794883666⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (307863255777) (384829069721) (461794883666) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece35 mixedPiece42
private theorem mixedPiece52 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨461794883666, 481036337152⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece53 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨481036337152, 500277790638⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece51 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨461794883666, 500277790638⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (461794883666) (481036337152) (500277790638) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece52 mixedPiece53
private theorem mixedPiece55 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨500277790638, 519519244124⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece56 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨519519244124, 538760697610⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece54 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨500277790638, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (500277790638) (519519244124) (538760697610) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece55 mixedPiece56
private theorem mixedPiece50 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨461794883666, 538760697610⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (461794883666) (500277790638) (538760697610) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece51 mixedPiece54
private theorem mixedPiece59 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨538760697610, 558002151096⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece60 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨558002151096, 577243604582⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece58 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨538760697610, 577243604582⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (538760697610) (558002151096) (577243604582) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece59 mixedPiece60
private theorem mixedPiece62 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨577243604582, 596485058068⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece63 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨596485058068, 615726511555⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece61 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨577243604582, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (577243604582) (596485058068) (615726511555) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece62 mixedPiece63
private theorem mixedPiece57 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨538760697610, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (538760697610) (577243604582) (615726511555) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece58 mixedPiece61
private theorem mixedPiece49 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨461794883666, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (461794883666) (538760697610) (615726511555) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece50 mixedPiece57
private theorem mixedPiece33 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨307863255777, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (307863255777) (461794883666) (615726511555) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece34 mixedPiece49
private theorem mixedPiece1 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (307863255777) (615726511555) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece2 mixedPiece33
private theorem mixedPiece69 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece70 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece68 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (615726511555) (634967965041) (654209418527) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece69 mixedPiece70
private theorem mixedPiece72 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece73 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece71 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (654209418527) (673450872013) (692692325499) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece72 mixedPiece73
private theorem mixedPiece67 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (615726511555) (654209418527) (692692325499) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece68 mixedPiece71
private theorem mixedPiece76 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece77 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece75 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (692692325499) (711933778985) (731175232471) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece76 mixedPiece77
private theorem mixedPiece79 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece80 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece78 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (731175232471) (750416685957) (769658139443) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece79 mixedPiece80
private theorem mixedPiece74 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (692692325499) (731175232471) (769658139443) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece75 mixedPiece78
private theorem mixedPiece66 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (615726511555) (692692325499) (769658139443) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece67 mixedPiece74
private theorem mixedPiece84 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece85 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece83 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (769658139443) (788899592929) (808141046415) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece84 mixedPiece85
private theorem mixedPiece87 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece88 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece86 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (808141046415) (827382499901) (846623953387) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece87 mixedPiece88
private theorem mixedPiece82 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (769658139443) (808141046415) (846623953387) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece83 mixedPiece86
private theorem mixedPiece91 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece92 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece90 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (846623953387) (865865406873) (885106860359) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece91 mixedPiece92
private theorem mixedPiece94 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece96 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨904348313845, 913969040588⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece97 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨913969040588, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece95 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (904348313845) (913969040588) (923589767332) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece96 mixedPiece97
private theorem mixedPiece93 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (885106860359) (904348313845) (923589767332) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece94 mixedPiece95
private theorem mixedPiece89 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (846623953387) (885106860359) (923589767332) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece90 mixedPiece93
private theorem mixedPiece81 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (769658139443) (846623953387) (923589767332) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece82 mixedPiece89
private theorem mixedPiece65 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (615726511555) (769658139443) (923589767332) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece66 mixedPiece81
private theorem mixedPiece103 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 933210494075⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece104 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨933210494075, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece102 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (923589767332) (933210494075) (942831220818) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece103 mixedPiece104
private theorem mixedPiece106 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨942831220818, 952451947561⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece107 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨952451947561, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece105 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (942831220818) (952451947561) (962072674304) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece106 mixedPiece107
private theorem mixedPiece101 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (923589767332) (942831220818) (962072674304) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece102 mixedPiece105
private theorem mixedPiece110 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨962072674304, 971693401047⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece111 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨971693401047, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece109 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (962072674304) (971693401047) (981314127790) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece110 mixedPiece111
private theorem mixedPiece113 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨981314127790, 990934854533⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece114 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨990934854533, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece112 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (981314127790) (990934854533) (1000555581276) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece113 mixedPiece114
private theorem mixedPiece108 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (962072674304) (981314127790) (1000555581276) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece109 mixedPiece112
private theorem mixedPiece100 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (923589767332) (962072674304) (1000555581276) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece101 mixedPiece108
private theorem mixedPiece118 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1000555581276, 1010176308019⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece119 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1010176308019, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece117 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1000555581276) (1010176308019) (1019797034762) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece118 mixedPiece119
private theorem mixedPiece121 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1019797034762, 1029417761505⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece122 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1029417761505, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece120 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1019797034762) (1029417761505) (1039038488248) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece121 mixedPiece122
private theorem mixedPiece116 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1000555581276) (1019797034762) (1039038488248) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece117 mixedPiece120
private theorem mixedPiece125 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1039038488248, 1048659214991⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece126 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1048659214991, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece124 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1039038488248) (1048659214991) (1058279941734) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece125 mixedPiece126
private theorem mixedPiece128 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1058279941734, 1067900668477⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece129 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1067900668477, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece127 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1058279941734) (1067900668477) (1077521395221) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece128 mixedPiece129
private theorem mixedPiece123 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1039038488248) (1058279941734) (1077521395221) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece124 mixedPiece127
private theorem mixedPiece115 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1000555581276) (1039038488248) (1077521395221) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece116 mixedPiece123
private theorem mixedPiece99 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (923589767332) (1000555581276) (1077521395221) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece100 mixedPiece115
private theorem mixedPiece134 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1077521395221, 1087142121964⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece135 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1087142121964, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece133 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1077521395221) (1087142121964) (1096762848707) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece134 mixedPiece135
private theorem mixedPiece137 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1096762848707, 1106383575450⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece138 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1106383575450, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece136 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1096762848707) (1106383575450) (1116004302193) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece137 mixedPiece138
private theorem mixedPiece132 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1077521395221) (1096762848707) (1116004302193) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece133 mixedPiece136
private theorem mixedPiece141 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1116004302193, 1125625028936⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece142 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1125625028936, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece140 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1116004302193) (1125625028936) (1135245755679) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece141 mixedPiece142
private theorem mixedPiece144 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1135245755679, 1144866482422⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece145 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1144866482422, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece143 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1135245755679) (1144866482422) (1154487209165) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece144 mixedPiece145
private theorem mixedPiece139 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1116004302193) (1135245755679) (1154487209165) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece140 mixedPiece143
private theorem mixedPiece131 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1077521395221) (1116004302193) (1154487209165) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece132 mixedPiece139
private theorem mixedPiece149 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1154487209165, 1164107935908⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece150 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1164107935908, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece148 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1154487209165) (1164107935908) (1173728662651) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece149 mixedPiece150
private theorem mixedPiece152 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1173728662651, 1183349389394⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece153 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1183349389394, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece151 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1173728662651) (1183349389394) (1192970116137) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece152 mixedPiece153
private theorem mixedPiece147 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1154487209165) (1173728662651) (1192970116137) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece148 mixedPiece151
private theorem mixedPiece156 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1192970116137, 1202590842880⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece157 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1202590842880, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece155 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1192970116137) (1202590842880) (1212211569623) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece156 mixedPiece157
private theorem mixedPiece159 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1212211569623, 1221832296366⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece160 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1221832296366, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem mixedPiece158 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1212211569623) (1221832296366) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece159 mixedPiece160
private theorem mixedPiece154 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1192970116137) (1212211569623) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece155 mixedPiece158
private theorem mixedPiece146 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1154487209165) (1192970116137) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece147 mixedPiece154
private theorem mixedPiece130 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (1077521395221) (1154487209165) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece131 mixedPiece146
private theorem mixedPiece98 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨923589767332, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (923589767332) (1077521395221) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece99 mixedPiece130
private theorem mixedPiece64 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (615726511555) (923589767332) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece65 mixedPiece98
private theorem mixedPiece0 : HasBounds .mixedCurvature (RectB ⟨0, 0⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .mixedCurvature (0) (615726511555) (1231453023110) ⟨0, 0⟩ ⟨0, 0⟩ mixedPiece1 mixedPiece64

theorem mixedKernelBound : HasBounds .mixedCurvature (initialBox .mixedCurvature) := by
  have h : initialBox .mixedCurvature = (RectB ⟨0, 0⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact mixedPiece0

end Tridisk.Certificates.TriangleDerivativeChecks
