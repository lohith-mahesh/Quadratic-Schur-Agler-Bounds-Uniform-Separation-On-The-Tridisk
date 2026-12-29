import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem innerPiece11 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece12 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece10 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨0, 19241453486⟩ ⟨0, 0⟩ innerPiece11 innerPiece12
private theorem innerPiece14 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece15 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece13 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨19241453486, 38482906972⟩ ⟨0, 0⟩ innerPiece14 innerPiece15
private theorem innerPiece9 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (19241453486) (38482906972) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece10 innerPiece13
private theorem innerPiece16 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece8 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨0, 38482906972⟩ ⟨0, 0⟩ innerPiece9 innerPiece16
private theorem innerPiece20 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece21 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece19 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨38482906972, 57724360458⟩ ⟨0, 0⟩ innerPiece20 innerPiece21
private theorem innerPiece23 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece24 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece22 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨57724360458, 76965813944⟩ ⟨0, 0⟩ innerPiece23 innerPiece24
private theorem innerPiece18 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (38482906972) (57724360458) (76965813944) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece19 innerPiece22
private theorem innerPiece25 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece17 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨38482906972, 76965813944⟩ ⟨0, 0⟩ innerPiece18 innerPiece25
private theorem innerPiece7 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (38482906972) (76965813944) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece8 innerPiece17
private theorem innerPiece28 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece29 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece27 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨0, 38482906972⟩ ⟨0, 0⟩ innerPiece28 innerPiece29
private theorem innerPiece31 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece32 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece30 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨38482906972, 76965813944⟩ ⟨0, 0⟩ innerPiece31 innerPiece32
private theorem innerPiece26 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (38482906972) (76965813944) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece27 innerPiece30
private theorem innerPiece6 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨0, 76965813944⟩ ⟨0, 0⟩ innerPiece7 innerPiece26
private theorem innerPiece38 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece39 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece37 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨76965813944, 96207267430⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨76965813944, 96207267430⟩ ⟨0, 0⟩ innerPiece38 innerPiece39
private theorem innerPiece41 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece42 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece40 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨96207267430, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨96207267430, 115448720916⟩ ⟨0, 0⟩ innerPiece41 innerPiece42
private theorem innerPiece36 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (76965813944) (96207267430) (115448720916) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece37 innerPiece40
private theorem innerPiece43 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece35 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨76965813944, 115448720916⟩ ⟨0, 0⟩ innerPiece36 innerPiece43
private theorem innerPiece47 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece48 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece46 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨115448720916, 134690174402⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨115448720916, 134690174402⟩ ⟨0, 0⟩ innerPiece47 innerPiece48
private theorem innerPiece50 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece51 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece49 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨134690174402, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨134690174402, 153931627888⟩ ⟨0, 0⟩ innerPiece50 innerPiece51
private theorem innerPiece45 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (115448720916) (134690174402) (153931627888) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece46 innerPiece49
private theorem innerPiece52 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece44 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨115448720916, 153931627888⟩ ⟨0, 0⟩ innerPiece45 innerPiece52
private theorem innerPiece34 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (76965813944) (115448720916) (153931627888) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece35 innerPiece44
private theorem innerPiece55 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece56 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece54 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨76965813944, 115448720916⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨76965813944, 115448720916⟩ ⟨0, 0⟩ innerPiece55 innerPiece56
private theorem innerPiece58 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece59 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece57 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨115448720916, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨115448720916, 153931627888⟩ ⟨0, 0⟩ innerPiece58 innerPiece59
private theorem innerPiece53 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (76965813944) (115448720916) (153931627888) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece54 innerPiece57
private theorem innerPiece33 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨76965813944, 153931627888⟩ ⟨0, 0⟩ innerPiece34 innerPiece53
private theorem innerPiece5 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (76965813944) (153931627888) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece6 innerPiece33
private theorem innerPiece62 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece63 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece61 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨0, 76965813944⟩ ⟨0, 0⟩ innerPiece62 innerPiece63
private theorem innerPiece65 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece66 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece64 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨76965813944, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨76965813944, 153931627888⟩ ⟨0, 0⟩ innerPiece65 innerPiece66
private theorem innerPiece60 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (76965813944) (153931627888) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece61 innerPiece64
private theorem innerPiece4 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨0, 153931627888⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨0, 153931627888⟩ ⟨0, 0⟩ innerPiece5 innerPiece60
private theorem innerPiece74 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece75 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece73 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨153931627888, 173173081374⟩ ⟨0, 0⟩ innerPiece74 innerPiece75
private theorem innerPiece77 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece78 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece76 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨173173081374, 192414534860⟩ ⟨0, 0⟩ innerPiece77 innerPiece78
private theorem innerPiece72 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (153931627888) (173173081374) (192414534860) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece73 innerPiece76
private theorem innerPiece79 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece71 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨153931627888, 192414534860⟩ ⟨0, 0⟩ innerPiece72 innerPiece79
private theorem innerPiece83 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece84 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece82 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨192414534860, 211655988346⟩ ⟨0, 0⟩ innerPiece83 innerPiece84
private theorem innerPiece86 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece87 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece85 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨211655988346, 230897441832⟩ ⟨0, 0⟩ innerPiece86 innerPiece87
private theorem innerPiece81 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (192414534860) (211655988346) (230897441832) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece82 innerPiece85
private theorem innerPiece88 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece80 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨192414534860, 230897441832⟩ ⟨0, 0⟩ innerPiece81 innerPiece88
private theorem innerPiece70 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (153931627888) (192414534860) (230897441832) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece71 innerPiece80
private theorem innerPiece91 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece92 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece90 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨153931627888, 192414534860⟩ ⟨0, 0⟩ innerPiece91 innerPiece92
private theorem innerPiece94 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece95 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece93 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨192414534860, 230897441832⟩ ⟨0, 0⟩ innerPiece94 innerPiece95
private theorem innerPiece89 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (153931627888) (192414534860) (230897441832) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece90 innerPiece93
private theorem innerPiece69 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨153931627888, 230897441832⟩ ⟨0, 0⟩ innerPiece70 innerPiece89
private theorem innerPiece101 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece102 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece100 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨230897441832, 250138895318⟩ ⟨0, 0⟩ innerPiece101 innerPiece102
private theorem innerPiece104 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece105 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece103 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨250138895318, 269380348804⟩ ⟨0, 0⟩ innerPiece104 innerPiece105
private theorem innerPiece99 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (230897441832) (250138895318) (269380348804) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece100 innerPiece103
private theorem innerPiece106 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece98 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨230897441832, 269380348804⟩ ⟨0, 0⟩ innerPiece99 innerPiece106
private theorem innerPiece110 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece111 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece109 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨269380348804, 288621802290⟩ ⟨0, 0⟩ innerPiece110 innerPiece111
private theorem innerPiece113 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece114 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece112 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨288621802290, 307863255777⟩ ⟨0, 0⟩ innerPiece113 innerPiece114
private theorem innerPiece108 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (269380348804) (288621802290) (307863255777) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece109 innerPiece112
private theorem innerPiece115 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece107 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨269380348804, 307863255777⟩ ⟨0, 0⟩ innerPiece108 innerPiece115
private theorem innerPiece97 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (230897441832) (269380348804) (307863255777) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece98 innerPiece107
private theorem innerPiece118 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece119 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece117 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨230897441832, 269380348804⟩ ⟨0, 0⟩ innerPiece118 innerPiece119
private theorem innerPiece121 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece122 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece120 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨269380348804, 307863255777⟩ ⟨0, 0⟩ innerPiece121 innerPiece122
private theorem innerPiece116 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (230897441832) (269380348804) (307863255777) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece117 innerPiece120
private theorem innerPiece96 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨230897441832, 307863255777⟩ ⟨0, 0⟩ innerPiece97 innerPiece116
private theorem innerPiece68 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (153931627888) (230897441832) (307863255777) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece69 innerPiece96
private theorem innerPiece125 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece126 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece124 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨153931627888, 230897441832⟩ ⟨0, 0⟩ innerPiece125 innerPiece126
private theorem innerPiece128 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece129 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece127 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨230897441832, 307863255777⟩ ⟨0, 0⟩ innerPiece128 innerPiece129
private theorem innerPiece123 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (153931627888) (230897441832) (307863255777) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece124 innerPiece127
private theorem innerPiece67 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨153931627888, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨153931627888, 307863255777⟩ ⟨0, 0⟩ innerPiece68 innerPiece123
theorem innerPiece3 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨0, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (153931627888) (307863255777) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece4 innerPiece67

end Tridisk.Certificates.TriangleDerivativeChecks
