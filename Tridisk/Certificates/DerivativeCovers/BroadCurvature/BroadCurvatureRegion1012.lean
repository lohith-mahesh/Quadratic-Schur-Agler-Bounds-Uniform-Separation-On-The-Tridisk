import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1019 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨769658139443, 779278866186⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1020 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨769658139443, 779278866186⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1018 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨769658139443, 779278866186⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨769658139443, 779278866186⟩ ⟨0, 0⟩ broadPiece1019 broadPiece1020
private theorem broadPiece1022 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨779278866186, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1023 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨779278866186, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1021 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨779278866186, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨779278866186, 788899592929⟩ ⟨0, 0⟩ broadPiece1022 broadPiece1023
private theorem broadPiece1017 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (779278866186) (788899592929) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1018 broadPiece1021
private theorem broadPiece1025 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨769658139443, 779278866186⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1026 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨779278866186, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1024 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (779278866186) (788899592929) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece1025 broadPiece1026
private theorem broadPiece1016 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨769658139443, 788899592929⟩ ⟨0, 0⟩ broadPiece1017 broadPiece1024
private theorem broadPiece1030 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨788899592929, 798520319672⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1031 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨788899592929, 798520319672⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1029 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨788899592929, 798520319672⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨788899592929, 798520319672⟩ ⟨0, 0⟩ broadPiece1030 broadPiece1031
private theorem broadPiece1033 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨798520319672, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1034 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨798520319672, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1032 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨798520319672, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨798520319672, 808141046415⟩ ⟨0, 0⟩ broadPiece1033 broadPiece1034
private theorem broadPiece1028 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (788899592929) (798520319672) (808141046415) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1029 broadPiece1032
private theorem broadPiece1036 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨788899592929, 798520319672⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1037 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨798520319672, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1035 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (788899592929) (798520319672) (808141046415) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece1036 broadPiece1037
private theorem broadPiece1027 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨788899592929, 808141046415⟩ ⟨0, 0⟩ broadPiece1028 broadPiece1035
private theorem broadPiece1015 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (788899592929) (808141046415) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1016 broadPiece1027
private theorem broadPiece1040 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1041 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1039 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨769658139443, 788899592929⟩ ⟨0, 0⟩ broadPiece1040 broadPiece1041
private theorem broadPiece1043 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1044 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1042 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨788899592929, 808141046415⟩ ⟨0, 0⟩ broadPiece1043 broadPiece1044
private theorem broadPiece1038 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (788899592929) (808141046415) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1039 broadPiece1042
private theorem broadPiece1014 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨769658139443, 808141046415⟩ ⟨0, 0⟩ broadPiece1015 broadPiece1038
private theorem broadPiece1050 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨808141046415, 817761773158⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1051 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨808141046415, 817761773158⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1049 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨808141046415, 817761773158⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨808141046415, 817761773158⟩ ⟨0, 0⟩ broadPiece1050 broadPiece1051
private theorem broadPiece1053 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨817761773158, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1054 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨817761773158, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1052 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨817761773158, 827382499901⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨817761773158, 827382499901⟩ ⟨0, 0⟩ broadPiece1053 broadPiece1054
private theorem broadPiece1048 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (808141046415) (817761773158) (827382499901) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1049 broadPiece1052
private theorem broadPiece1055 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1047 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨808141046415, 827382499901⟩ ⟨0, 0⟩ broadPiece1048 broadPiece1055
private theorem broadPiece1059 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨827382499901, 837003226644⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1060 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨827382499901, 837003226644⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1058 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨827382499901, 837003226644⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨827382499901, 837003226644⟩ ⟨0, 0⟩ broadPiece1059 broadPiece1060
private theorem broadPiece1062 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨837003226644, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1063 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨837003226644, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1061 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨837003226644, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨837003226644, 846623953387⟩ ⟨0, 0⟩ broadPiece1062 broadPiece1063
private theorem broadPiece1057 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (827382499901) (837003226644) (846623953387) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1058 broadPiece1061
private theorem broadPiece1064 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1056 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨827382499901, 846623953387⟩ ⟨0, 0⟩ broadPiece1057 broadPiece1064
private theorem broadPiece1046 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (808141046415) (827382499901) (846623953387) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1047 broadPiece1056
private theorem broadPiece1067 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1068 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1066 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨808141046415, 827382499901⟩ ⟨0, 0⟩ broadPiece1067 broadPiece1068
private theorem broadPiece1070 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1071 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1069 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨827382499901, 846623953387⟩ ⟨0, 0⟩ broadPiece1070 broadPiece1071
private theorem broadPiece1065 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (808141046415) (827382499901) (846623953387) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1066 broadPiece1069
private theorem broadPiece1045 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨808141046415, 846623953387⟩ ⟨0, 0⟩ broadPiece1046 broadPiece1065
private theorem broadPiece1013 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (808141046415) (846623953387) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1014 broadPiece1045
private theorem broadPiece1075 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1076 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1074 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (788899592929) (808141046415) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece1075 broadPiece1076
private theorem broadPiece1077 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1073 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨769658139443, 808141046415⟩ ⟨0, 0⟩ broadPiece1074 broadPiece1077
private theorem broadPiece1079 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1080 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1078 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨808141046415, 846623953387⟩ ⟨0, 0⟩ broadPiece1079 broadPiece1080
private theorem broadPiece1072 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (769658139443) (808141046415) (846623953387) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1073 broadPiece1078
theorem broadPiece1012 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨769658139443, 846623953387⟩ ⟨0, 0⟩ broadPiece1013 broadPiece1072

end Tridisk.Certificates.TriangleDerivativeChecks
