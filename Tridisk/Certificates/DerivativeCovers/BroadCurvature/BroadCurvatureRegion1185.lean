import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1193 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨923589767332, 933210494075⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1194 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨923589767332, 933210494075⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1192 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨923589767332, 933210494075⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨923589767332, 933210494075⟩ ⟨0, 0⟩ broadPiece1193 broadPiece1194
private theorem broadPiece1196 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨933210494075, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1197 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨933210494075, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1195 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨933210494075, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨933210494075, 942831220818⟩ ⟨0, 0⟩ broadPiece1196 broadPiece1197
private theorem broadPiece1191 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (933210494075) (942831220818) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1192 broadPiece1195
private theorem broadPiece1198 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1190 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨923589767332, 942831220818⟩ ⟨0, 0⟩ broadPiece1191 broadPiece1198
private theorem broadPiece1202 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨942831220818, 952451947561⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1203 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨942831220818, 952451947561⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1201 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨942831220818, 952451947561⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨942831220818, 952451947561⟩ ⟨0, 0⟩ broadPiece1202 broadPiece1203
private theorem broadPiece1205 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨952451947561, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1206 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨952451947561, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1204 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨952451947561, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨952451947561, 962072674304⟩ ⟨0, 0⟩ broadPiece1205 broadPiece1206
private theorem broadPiece1200 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (942831220818) (952451947561) (962072674304) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1201 broadPiece1204
private theorem broadPiece1207 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1199 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨942831220818, 962072674304⟩ ⟨0, 0⟩ broadPiece1200 broadPiece1207
private theorem broadPiece1189 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (942831220818) (962072674304) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1190 broadPiece1199
private theorem broadPiece1210 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1211 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1209 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨923589767332, 942831220818⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨923589767332, 942831220818⟩ ⟨0, 0⟩ broadPiece1210 broadPiece1211
private theorem broadPiece1213 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1214 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1212 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨942831220818, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨942831220818, 962072674304⟩ ⟨0, 0⟩ broadPiece1213 broadPiece1214
private theorem broadPiece1208 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (942831220818) (962072674304) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1209 broadPiece1212
private theorem broadPiece1188 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨923589767332, 962072674304⟩ ⟨0, 0⟩ broadPiece1189 broadPiece1208
private theorem broadPiece1220 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨962072674304, 971693401047⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1221 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨962072674304, 971693401047⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1219 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨962072674304, 971693401047⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨962072674304, 971693401047⟩ ⟨0, 0⟩ broadPiece1220 broadPiece1221
private theorem broadPiece1223 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨971693401047, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1224 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨971693401047, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1222 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨971693401047, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨971693401047, 981314127790⟩ ⟨0, 0⟩ broadPiece1223 broadPiece1224
private theorem broadPiece1218 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (962072674304) (971693401047) (981314127790) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1219 broadPiece1222
private theorem broadPiece1225 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1217 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨962072674304, 981314127790⟩ ⟨0, 0⟩ broadPiece1218 broadPiece1225
private theorem broadPiece1229 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨981314127790, 990934854533⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1230 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨981314127790, 990934854533⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1228 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨981314127790, 990934854533⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨981314127790, 990934854533⟩ ⟨0, 0⟩ broadPiece1229 broadPiece1230
private theorem broadPiece1232 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨990934854533, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1233 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨990934854533, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1231 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨990934854533, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨990934854533, 1000555581276⟩ ⟨0, 0⟩ broadPiece1232 broadPiece1233
private theorem broadPiece1227 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (981314127790) (990934854533) (1000555581276) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1228 broadPiece1231
private theorem broadPiece1234 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1226 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩ broadPiece1227 broadPiece1234
private theorem broadPiece1216 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (962072674304) (981314127790) (1000555581276) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1217 broadPiece1226
private theorem broadPiece1237 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1238 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1236 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨962072674304, 981314127790⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨962072674304, 981314127790⟩ ⟨0, 0⟩ broadPiece1237 broadPiece1238
private theorem broadPiece1240 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1241 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1239 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨981314127790, 1000555581276⟩ ⟨0, 0⟩ broadPiece1240 broadPiece1241
private theorem broadPiece1235 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (962072674304) (981314127790) (1000555581276) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1236 broadPiece1239
private theorem broadPiece1215 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩ broadPiece1216 broadPiece1235
private theorem broadPiece1187 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (962072674304) (1000555581276) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1188 broadPiece1215
private theorem broadPiece1244 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1245 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1243 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨923589767332, 962072674304⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨923589767332, 962072674304⟩ ⟨0, 0⟩ broadPiece1244 broadPiece1245
private theorem broadPiece1247 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1248 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1246 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨962072674304, 1000555581276⟩ ⟨0, 0⟩ broadPiece1247 broadPiece1248
private theorem broadPiece1242 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (962072674304) (1000555581276) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1243 broadPiece1246
private theorem broadPiece1186 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨923589767332, 1000555581276⟩ ⟨0, 0⟩ broadPiece1187 broadPiece1242
private theorem broadPiece1256 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1000555581276, 1010176308019⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1257 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1000555581276, 1010176308019⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1255 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1000555581276, 1010176308019⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1000555581276, 1010176308019⟩ ⟨0, 0⟩ broadPiece1256 broadPiece1257
private theorem broadPiece1259 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1010176308019, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1260 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1010176308019, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1258 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1010176308019, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1010176308019, 1019797034762⟩ ⟨0, 0⟩ broadPiece1259 broadPiece1260
private theorem broadPiece1254 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1010176308019) (1019797034762) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1255 broadPiece1258
private theorem broadPiece1261 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1253 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩ broadPiece1254 broadPiece1261
private theorem broadPiece1265 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1019797034762, 1029417761505⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1266 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1019797034762, 1029417761505⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1264 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1019797034762, 1029417761505⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1019797034762, 1029417761505⟩ ⟨0, 0⟩ broadPiece1265 broadPiece1266
private theorem broadPiece1268 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1029417761505, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1269 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1029417761505, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1267 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1029417761505, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1029417761505, 1039038488248⟩ ⟨0, 0⟩ broadPiece1268 broadPiece1269
private theorem broadPiece1263 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1019797034762) (1029417761505) (1039038488248) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1264 broadPiece1267
private theorem broadPiece1270 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1262 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩ broadPiece1263 broadPiece1270
private theorem broadPiece1252 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1019797034762) (1039038488248) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1253 broadPiece1262
private theorem broadPiece1273 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1274 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1272 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1000555581276, 1019797034762⟩ ⟨0, 0⟩ broadPiece1273 broadPiece1274
private theorem broadPiece1276 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1277 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1275 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1019797034762, 1039038488248⟩ ⟨0, 0⟩ broadPiece1276 broadPiece1277
private theorem broadPiece1271 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1019797034762) (1039038488248) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1272 broadPiece1275
private theorem broadPiece1251 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩ broadPiece1252 broadPiece1271
private theorem broadPiece1283 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1039038488248, 1048659214991⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1284 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1039038488248, 1048659214991⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1282 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1039038488248, 1048659214991⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1039038488248, 1048659214991⟩ ⟨0, 0⟩ broadPiece1283 broadPiece1284
private theorem broadPiece1286 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1048659214991, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1287 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1048659214991, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1285 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1048659214991, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1048659214991, 1058279941734⟩ ⟨0, 0⟩ broadPiece1286 broadPiece1287
private theorem broadPiece1281 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1039038488248) (1048659214991) (1058279941734) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1282 broadPiece1285
private theorem broadPiece1288 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1280 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩ broadPiece1281 broadPiece1288
private theorem broadPiece1292 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1058279941734, 1067900668477⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1293 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1058279941734, 1067900668477⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1291 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1058279941734, 1067900668477⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1058279941734, 1067900668477⟩ ⟨0, 0⟩ broadPiece1292 broadPiece1293
private theorem broadPiece1295 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1067900668477, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1296 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1067900668477, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1294 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1067900668477, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1067900668477, 1077521395221⟩ ⟨0, 0⟩ broadPiece1295 broadPiece1296
private theorem broadPiece1290 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1058279941734) (1067900668477) (1077521395221) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1291 broadPiece1294
private theorem broadPiece1297 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1289 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩ broadPiece1290 broadPiece1297
private theorem broadPiece1279 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1039038488248) (1058279941734) (1077521395221) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1280 broadPiece1289
private theorem broadPiece1300 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1301 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1299 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1039038488248, 1058279941734⟩ ⟨0, 0⟩ broadPiece1300 broadPiece1301
private theorem broadPiece1303 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1304 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1302 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1058279941734, 1077521395221⟩ ⟨0, 0⟩ broadPiece1303 broadPiece1304
private theorem broadPiece1298 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1039038488248) (1058279941734) (1077521395221) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1299 broadPiece1302
private theorem broadPiece1278 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩ broadPiece1279 broadPiece1298
private theorem broadPiece1250 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1039038488248) (1077521395221) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1251 broadPiece1278
private theorem broadPiece1307 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1308 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1306 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1000555581276, 1039038488248⟩ ⟨0, 0⟩ broadPiece1307 broadPiece1308
private theorem broadPiece1310 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1311 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1309 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1039038488248, 1077521395221⟩ ⟨0, 0⟩ broadPiece1310 broadPiece1311
private theorem broadPiece1305 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1000555581276) (1039038488248) (1077521395221) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1306 broadPiece1309
private theorem broadPiece1249 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨1000555581276, 1077521395221⟩ ⟨0, 0⟩ broadPiece1250 broadPiece1305
theorem broadPiece1185 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨923589767332, 1077521395221⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (923589767332) (1000555581276) (1077521395221) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece1186 broadPiece1249

end Tridisk.Certificates.TriangleDerivativeChecks
