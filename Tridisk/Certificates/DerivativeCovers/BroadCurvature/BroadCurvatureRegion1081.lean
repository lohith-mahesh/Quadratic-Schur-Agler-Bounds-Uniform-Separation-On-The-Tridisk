import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1088 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨846623953387, 856244680130⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1089 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨846623953387, 856244680130⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1087 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨846623953387, 856244680130⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨846623953387, 856244680130⟩ ⟨0, 0⟩ broadPiece1088 broadPiece1089
private theorem broadPiece1091 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨856244680130, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1092 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨856244680130, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1090 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨856244680130, 865865406873⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨856244680130, 865865406873⟩ ⟨0, 0⟩ broadPiece1091 broadPiece1092
private theorem broadPiece1086 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (856244680130) (865865406873) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1087 broadPiece1090
private theorem broadPiece1093 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1085 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨846623953387, 865865406873⟩ ⟨0, 0⟩ broadPiece1086 broadPiece1093
private theorem broadPiece1097 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨865865406873, 875486133616⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1098 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨865865406873, 875486133616⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1096 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨865865406873, 875486133616⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨865865406873, 875486133616⟩ ⟨0, 0⟩ broadPiece1097 broadPiece1098
private theorem broadPiece1100 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨875486133616, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1101 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨875486133616, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1099 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨875486133616, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨875486133616, 885106860359⟩ ⟨0, 0⟩ broadPiece1100 broadPiece1101
private theorem broadPiece1095 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (865865406873) (875486133616) (885106860359) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1096 broadPiece1099
private theorem broadPiece1102 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1094 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨865865406873, 885106860359⟩ ⟨0, 0⟩ broadPiece1095 broadPiece1102
private theorem broadPiece1084 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (865865406873) (885106860359) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1085 broadPiece1094
private theorem broadPiece1105 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1106 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1104 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨846623953387, 865865406873⟩ ⟨0, 0⟩ broadPiece1105 broadPiece1106
private theorem broadPiece1108 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1109 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1107 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨865865406873, 885106860359⟩ ⟨0, 0⟩ broadPiece1108 broadPiece1109
private theorem broadPiece1103 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (865865406873) (885106860359) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1104 broadPiece1107
private theorem broadPiece1083 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨846623953387, 885106860359⟩ ⟨0, 0⟩ broadPiece1084 broadPiece1103
private theorem broadPiece1115 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨885106860359, 894727587102⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1116 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨885106860359, 894727587102⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1114 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨885106860359, 894727587102⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨885106860359, 894727587102⟩ ⟨0, 0⟩ broadPiece1115 broadPiece1116
private theorem broadPiece1118 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨894727587102, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1119 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨894727587102, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1117 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨894727587102, 904348313845⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨894727587102, 904348313845⟩ ⟨0, 0⟩ broadPiece1118 broadPiece1119
private theorem broadPiece1113 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (885106860359) (894727587102) (904348313845) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1114 broadPiece1117
private theorem broadPiece1120 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1112 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨885106860359, 904348313845⟩ ⟨0, 0⟩ broadPiece1113 broadPiece1120
private theorem broadPiece1124 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨904348313845, 913969040588⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1125 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨904348313845, 913969040588⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1123 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨904348313845, 913969040588⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨904348313845, 913969040588⟩ ⟨0, 0⟩ broadPiece1124 broadPiece1125
private theorem broadPiece1127 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨913969040588, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1128 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨913969040588, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1126 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨913969040588, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨913969040588, 923589767332⟩ ⟨0, 0⟩ broadPiece1127 broadPiece1128
private theorem broadPiece1122 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (904348313845) (913969040588) (923589767332) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1123 broadPiece1126
private theorem broadPiece1129 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1121 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨904348313845, 923589767332⟩ ⟨0, 0⟩ broadPiece1122 broadPiece1129
private theorem broadPiece1111 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (885106860359) (904348313845) (923589767332) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1112 broadPiece1121
private theorem broadPiece1132 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1133 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1131 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨885106860359, 904348313845⟩ ⟨0, 0⟩ broadPiece1132 broadPiece1133
private theorem broadPiece1135 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1136 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1134 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨904348313845, 923589767332⟩ ⟨0, 0⟩ broadPiece1135 broadPiece1136
private theorem broadPiece1130 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (885106860359) (904348313845) (923589767332) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1131 broadPiece1134
private theorem broadPiece1110 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨885106860359, 923589767332⟩ ⟨0, 0⟩ broadPiece1111 broadPiece1130
private theorem broadPiece1082 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (885106860359) (923589767332) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1083 broadPiece1110
private theorem broadPiece1139 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1140 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1138 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨846623953387, 885106860359⟩ ⟨0, 0⟩ broadPiece1139 broadPiece1140
private theorem broadPiece1142 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1143 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1141 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨885106860359, 923589767332⟩ ⟨0, 0⟩ broadPiece1142 broadPiece1143
private theorem broadPiece1137 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (846623953387) (885106860359) (923589767332) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1138 broadPiece1141
theorem broadPiece1081 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨846623953387, 923589767332⟩ ⟨0, 0⟩ broadPiece1082 broadPiece1137

end Tridisk.Certificates.TriangleDerivativeChecks
