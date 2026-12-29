import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece218 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece219 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece217 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨153931627888, 163552354631⟩ ⟨0, 0⟩ broadPiece218 broadPiece219
private theorem broadPiece221 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece222 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece220 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨163552354631, 173173081374⟩ ⟨0, 0⟩ broadPiece221 broadPiece222
private theorem broadPiece216 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (163552354631) (173173081374) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece217 broadPiece220
private theorem broadPiece225 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece226 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece224 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨153931627888, 163552354631⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨153931627888, 163552354631⟩ ⟨0, 0⟩ broadPiece225 broadPiece226
private theorem broadPiece228 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece229 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece227 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨163552354631, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨163552354631, 173173081374⟩ ⟨0, 0⟩ broadPiece228 broadPiece229
private theorem broadPiece223 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (163552354631) (173173081374) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece224 broadPiece227
private theorem broadPiece215 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨153931627888, 173173081374⟩ ⟨0, 0⟩ broadPiece216 broadPiece223
private theorem broadPiece233 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece234 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece232 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨173173081374, 182793808117⟩ ⟨0, 0⟩ broadPiece233 broadPiece234
private theorem broadPiece236 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece237 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece235 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨182793808117, 192414534860⟩ ⟨0, 0⟩ broadPiece236 broadPiece237
private theorem broadPiece231 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (173173081374) (182793808117) (192414534860) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece232 broadPiece235
private theorem broadPiece240 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece241 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece239 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨173173081374, 182793808117⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨173173081374, 182793808117⟩ ⟨0, 0⟩ broadPiece240 broadPiece241
private theorem broadPiece243 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece244 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece242 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨182793808117, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨182793808117, 192414534860⟩ ⟨0, 0⟩ broadPiece243 broadPiece244
private theorem broadPiece238 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (173173081374) (182793808117) (192414534860) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece239 broadPiece242
private theorem broadPiece230 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨173173081374, 192414534860⟩ ⟨0, 0⟩ broadPiece231 broadPiece238
private theorem broadPiece214 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (173173081374) (192414534860) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece215 broadPiece230
private theorem broadPiece247 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece248 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece246 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨153931627888, 173173081374⟩ ⟨0, 0⟩ broadPiece247 broadPiece248
private theorem broadPiece250 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece251 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece249 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨173173081374, 192414534860⟩ ⟨0, 0⟩ broadPiece250 broadPiece251
private theorem broadPiece245 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (173173081374) (192414534860) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece246 broadPiece249
private theorem broadPiece213 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨153931627888, 192414534860⟩ ⟨0, 0⟩ broadPiece214 broadPiece245
private theorem broadPiece257 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece258 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece256 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨192414534860, 202035261603⟩ ⟨0, 0⟩ broadPiece257 broadPiece258
private theorem broadPiece260 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece261 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece259 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨202035261603, 211655988346⟩ ⟨0, 0⟩ broadPiece260 broadPiece261
private theorem broadPiece255 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (192414534860) (202035261603) (211655988346) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece256 broadPiece259
private theorem broadPiece264 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece265 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece263 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨192414534860, 202035261603⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨192414534860, 202035261603⟩ ⟨0, 0⟩ broadPiece264 broadPiece265
private theorem broadPiece267 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece268 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece266 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨202035261603, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨202035261603, 211655988346⟩ ⟨0, 0⟩ broadPiece267 broadPiece268
private theorem broadPiece262 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (192414534860) (202035261603) (211655988346) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece263 broadPiece266
private theorem broadPiece254 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨192414534860, 211655988346⟩ ⟨0, 0⟩ broadPiece255 broadPiece262
private theorem broadPiece272 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece273 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece271 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨211655988346, 221276715089⟩ ⟨0, 0⟩ broadPiece272 broadPiece273
private theorem broadPiece275 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece276 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece274 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨221276715089, 230897441832⟩ ⟨0, 0⟩ broadPiece275 broadPiece276
private theorem broadPiece270 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (211655988346) (221276715089) (230897441832) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece271 broadPiece274
private theorem broadPiece279 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece280 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece278 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨211655988346, 221276715089⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨211655988346, 221276715089⟩ ⟨0, 0⟩ broadPiece279 broadPiece280
private theorem broadPiece282 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece283 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece281 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨221276715089, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨221276715089, 230897441832⟩ ⟨0, 0⟩ broadPiece282 broadPiece283
private theorem broadPiece277 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (211655988346) (221276715089) (230897441832) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece278 broadPiece281
private theorem broadPiece269 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨211655988346, 230897441832⟩ ⟨0, 0⟩ broadPiece270 broadPiece277
private theorem broadPiece253 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (192414534860) (211655988346) (230897441832) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece254 broadPiece269
private theorem broadPiece286 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece287 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece285 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨192414534860, 211655988346⟩ ⟨0, 0⟩ broadPiece286 broadPiece287
private theorem broadPiece289 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece290 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece288 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨211655988346, 230897441832⟩ ⟨0, 0⟩ broadPiece289 broadPiece290
private theorem broadPiece284 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (192414534860) (211655988346) (230897441832) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece285 broadPiece288
private theorem broadPiece252 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨192414534860, 230897441832⟩ ⟨0, 0⟩ broadPiece253 broadPiece284
private theorem broadPiece212 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (192414534860) (230897441832) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece213 broadPiece252
private theorem broadPiece294 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨153931627888, 173173081374⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece295 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨173173081374, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece293 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (173173081374) (192414534860) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece294 broadPiece295
private theorem broadPiece296 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece292 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨153931627888, 192414534860⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨153931627888, 192414534860⟩ ⟨0, 0⟩ broadPiece293 broadPiece296
private theorem broadPiece299 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨192414534860, 211655988346⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece300 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨211655988346, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece298 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (192414534860) (211655988346) (230897441832) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece299 broadPiece300
private theorem broadPiece301 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece297 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨192414534860, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨192414534860, 230897441832⟩ ⟨0, 0⟩ broadPiece298 broadPiece301
private theorem broadPiece291 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (153931627888) (192414534860) (230897441832) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece292 broadPiece297
theorem broadPiece211 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨153931627888, 230897441832⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨153931627888, 230897441832⟩ ⟨0, 0⟩ broadPiece212 broadPiece291

end Tridisk.Certificates.TriangleDerivativeChecks
