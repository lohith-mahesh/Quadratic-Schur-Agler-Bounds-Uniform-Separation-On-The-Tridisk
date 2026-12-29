import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece923 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨692692325499, 702313052242⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece924 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨692692325499, 702313052242⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece922 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨692692325499, 702313052242⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨692692325499, 702313052242⟩ ⟨0, 0⟩ broadPiece923 broadPiece924
private theorem broadPiece926 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨702313052242, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece927 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨702313052242, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece925 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨702313052242, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨702313052242, 711933778985⟩ ⟨0, 0⟩ broadPiece926 broadPiece927
private theorem broadPiece921 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (702313052242) (711933778985) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece922 broadPiece925
private theorem broadPiece929 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨692692325499, 702313052242⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece930 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨702313052242, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece928 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (702313052242) (711933778985) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece929 broadPiece930
private theorem broadPiece920 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨692692325499, 711933778985⟩ ⟨0, 0⟩ broadPiece921 broadPiece928
private theorem broadPiece934 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨711933778985, 721554505728⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece935 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨711933778985, 721554505728⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece933 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨711933778985, 721554505728⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨711933778985, 721554505728⟩ ⟨0, 0⟩ broadPiece934 broadPiece935
private theorem broadPiece937 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨721554505728, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece938 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨721554505728, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece936 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨721554505728, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨721554505728, 731175232471⟩ ⟨0, 0⟩ broadPiece937 broadPiece938
private theorem broadPiece932 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (711933778985) (721554505728) (731175232471) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece933 broadPiece936
private theorem broadPiece940 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨711933778985, 721554505728⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece941 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨721554505728, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece939 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (711933778985) (721554505728) (731175232471) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece940 broadPiece941
private theorem broadPiece931 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨711933778985, 731175232471⟩ ⟨0, 0⟩ broadPiece932 broadPiece939
private theorem broadPiece919 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (711933778985) (731175232471) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece920 broadPiece931
private theorem broadPiece944 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece945 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece943 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨692692325499, 711933778985⟩ ⟨0, 0⟩ broadPiece944 broadPiece945
private theorem broadPiece947 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece948 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece946 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨711933778985, 731175232471⟩ ⟨0, 0⟩ broadPiece947 broadPiece948
private theorem broadPiece942 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (711933778985) (731175232471) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece943 broadPiece946
private theorem broadPiece918 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨692692325499, 731175232471⟩ ⟨0, 0⟩ broadPiece919 broadPiece942
private theorem broadPiece954 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨731175232471, 740795959214⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece955 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨731175232471, 740795959214⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece953 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨731175232471, 740795959214⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨731175232471, 740795959214⟩ ⟨0, 0⟩ broadPiece954 broadPiece955
private theorem broadPiece957 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨740795959214, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece958 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨740795959214, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece956 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨740795959214, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨740795959214, 750416685957⟩ ⟨0, 0⟩ broadPiece957 broadPiece958
private theorem broadPiece952 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (731175232471) (740795959214) (750416685957) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece953 broadPiece956
private theorem broadPiece960 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨731175232471, 740795959214⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece961 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨740795959214, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece959 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (731175232471) (740795959214) (750416685957) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece960 broadPiece961
private theorem broadPiece951 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨731175232471, 750416685957⟩ ⟨0, 0⟩ broadPiece952 broadPiece959
private theorem broadPiece965 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨750416685957, 760037412700⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece966 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨750416685957, 760037412700⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece964 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨750416685957, 760037412700⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨750416685957, 760037412700⟩ ⟨0, 0⟩ broadPiece965 broadPiece966
private theorem broadPiece968 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨760037412700, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece969 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨760037412700, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece967 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨760037412700, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨760037412700, 769658139443⟩ ⟨0, 0⟩ broadPiece968 broadPiece969
private theorem broadPiece963 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (750416685957) (760037412700) (769658139443) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece964 broadPiece967
private theorem broadPiece971 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨750416685957, 760037412700⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece972 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨760037412700, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece970 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (750416685957) (760037412700) (769658139443) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece971 broadPiece972
private theorem broadPiece962 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨750416685957, 769658139443⟩ ⟨0, 0⟩ broadPiece963 broadPiece970
private theorem broadPiece950 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (731175232471) (750416685957) (769658139443) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece951 broadPiece962
private theorem broadPiece975 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece976 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece974 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨731175232471, 750416685957⟩ ⟨0, 0⟩ broadPiece975 broadPiece976
private theorem broadPiece978 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece979 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece977 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨750416685957, 769658139443⟩ ⟨0, 0⟩ broadPiece978 broadPiece979
private theorem broadPiece973 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (731175232471) (750416685957) (769658139443) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece974 broadPiece977
private theorem broadPiece949 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨731175232471, 769658139443⟩ ⟨0, 0⟩ broadPiece950 broadPiece973
private theorem broadPiece917 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (731175232471) (769658139443) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece918 broadPiece949
private theorem broadPiece983 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece984 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece982 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (711933778985) (731175232471) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece983 broadPiece984
private theorem broadPiece985 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece981 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨692692325499, 731175232471⟩ ⟨0, 0⟩ broadPiece982 broadPiece985
private theorem broadPiece988 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece989 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece987 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (731175232471) (750416685957) (769658139443) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece988 broadPiece989
private theorem broadPiece990 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece986 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨731175232471, 769658139443⟩ ⟨0, 0⟩ broadPiece987 broadPiece990
private theorem broadPiece980 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (692692325499) (731175232471) (769658139443) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece981 broadPiece986
theorem broadPiece916 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨692692325499, 769658139443⟩ ⟨0, 0⟩ broadPiece917 broadPiece980

end Tridisk.Certificates.TriangleDerivativeChecks
