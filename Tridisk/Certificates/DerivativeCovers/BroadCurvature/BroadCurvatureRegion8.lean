import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece15 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece16 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece14 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨0, 9620726743⟩ ⟨0, 0⟩ broadPiece15 broadPiece16
private theorem broadPiece18 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece19 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece17 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨9620726743, 19241453486⟩ ⟨0, 0⟩ broadPiece18 broadPiece19
private theorem broadPiece13 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (9620726743) (19241453486) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece14 broadPiece17
private theorem broadPiece22 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece23 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece21 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨0, 9620726743⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨0, 9620726743⟩ ⟨0, 0⟩ broadPiece22 broadPiece23
private theorem broadPiece25 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece26 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece24 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨9620726743, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨9620726743, 19241453486⟩ ⟨0, 0⟩ broadPiece25 broadPiece26
private theorem broadPiece20 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (9620726743) (19241453486) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece21 broadPiece24
private theorem broadPiece12 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨0, 19241453486⟩ ⟨0, 0⟩ broadPiece13 broadPiece20
private theorem broadPiece30 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece31 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece29 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨19241453486, 28862180229⟩ ⟨0, 0⟩ broadPiece30 broadPiece31
private theorem broadPiece33 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece34 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece32 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨28862180229, 38482906972⟩ ⟨0, 0⟩ broadPiece33 broadPiece34
private theorem broadPiece28 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (19241453486) (28862180229) (38482906972) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece29 broadPiece32
private theorem broadPiece37 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece38 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece36 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨19241453486, 28862180229⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨19241453486, 28862180229⟩ ⟨0, 0⟩ broadPiece37 broadPiece38
private theorem broadPiece40 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece41 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece39 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨28862180229, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨28862180229, 38482906972⟩ ⟨0, 0⟩ broadPiece40 broadPiece41
private theorem broadPiece35 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (19241453486) (28862180229) (38482906972) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece36 broadPiece39
private theorem broadPiece27 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨19241453486, 38482906972⟩ ⟨0, 0⟩ broadPiece28 broadPiece35
private theorem broadPiece11 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (19241453486) (38482906972) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece12 broadPiece27
private theorem broadPiece44 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece45 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece43 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨0, 19241453486⟩ ⟨0, 0⟩ broadPiece44 broadPiece45
private theorem broadPiece47 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece48 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece46 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨19241453486, 38482906972⟩ ⟨0, 0⟩ broadPiece47 broadPiece48
private theorem broadPiece42 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (19241453486) (38482906972) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece43 broadPiece46
private theorem broadPiece10 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨0, 38482906972⟩ ⟨0, 0⟩ broadPiece11 broadPiece42
private theorem broadPiece54 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece55 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece53 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨38482906972, 48103633715⟩ ⟨0, 0⟩ broadPiece54 broadPiece55
private theorem broadPiece57 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece58 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece56 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨48103633715, 57724360458⟩ ⟨0, 0⟩ broadPiece57 broadPiece58
private theorem broadPiece52 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (38482906972) (48103633715) (57724360458) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece53 broadPiece56
private theorem broadPiece61 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece62 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece60 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨38482906972, 48103633715⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨38482906972, 48103633715⟩ ⟨0, 0⟩ broadPiece61 broadPiece62
private theorem broadPiece64 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece65 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece63 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨48103633715, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨48103633715, 57724360458⟩ ⟨0, 0⟩ broadPiece64 broadPiece65
private theorem broadPiece59 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (38482906972) (48103633715) (57724360458) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece60 broadPiece63
private theorem broadPiece51 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨38482906972, 57724360458⟩ ⟨0, 0⟩ broadPiece52 broadPiece59
private theorem broadPiece69 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece70 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece68 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨57724360458, 67345087201⟩ ⟨0, 0⟩ broadPiece69 broadPiece70
private theorem broadPiece72 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece73 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece71 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨67345087201, 76965813944⟩ ⟨0, 0⟩ broadPiece72 broadPiece73
private theorem broadPiece67 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (57724360458) (67345087201) (76965813944) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece68 broadPiece71
private theorem broadPiece76 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece77 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece75 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨57724360458, 67345087201⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨57724360458, 67345087201⟩ ⟨0, 0⟩ broadPiece76 broadPiece77
private theorem broadPiece79 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece80 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece78 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨67345087201, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨67345087201, 76965813944⟩ ⟨0, 0⟩ broadPiece79 broadPiece80
private theorem broadPiece74 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (57724360458) (67345087201) (76965813944) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece75 broadPiece78
private theorem broadPiece66 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨57724360458, 76965813944⟩ ⟨0, 0⟩ broadPiece67 broadPiece74
private theorem broadPiece50 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (38482906972) (57724360458) (76965813944) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece51 broadPiece66
private theorem broadPiece83 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece84 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece82 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨38482906972, 57724360458⟩ ⟨0, 0⟩ broadPiece83 broadPiece84
private theorem broadPiece86 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece87 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece85 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨57724360458, 76965813944⟩ ⟨0, 0⟩ broadPiece86 broadPiece87
private theorem broadPiece81 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (38482906972) (57724360458) (76965813944) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece82 broadPiece85
private theorem broadPiece49 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨38482906972, 76965813944⟩ ⟨0, 0⟩ broadPiece50 broadPiece81
private theorem broadPiece9 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (38482906972) (76965813944) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece10 broadPiece49
private theorem broadPiece91 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨0, 19241453486⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece92 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨19241453486, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece90 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (19241453486) (38482906972) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece91 broadPiece92
private theorem broadPiece93 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece89 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨0, 38482906972⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨0, 38482906972⟩ ⟨0, 0⟩ broadPiece90 broadPiece93
private theorem broadPiece96 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨38482906972, 57724360458⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece97 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨57724360458, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece95 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (38482906972) (57724360458) (76965813944) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece96 broadPiece97
private theorem broadPiece98 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece94 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨38482906972, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨38482906972, 76965813944⟩ ⟨0, 0⟩ broadPiece95 broadPiece98
private theorem broadPiece88 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (0) (38482906972) (76965813944) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece89 broadPiece94
theorem broadPiece8 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨0, 76965813944⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨0, 76965813944⟩ ⟨0, 0⟩ broadPiece9 broadPiece88

end Tridisk.Certificates.TriangleDerivativeChecks
