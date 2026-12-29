import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem innerPiece266 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece267 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece265 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨615726511555, 634967965041⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨615726511555, 634967965041⟩ ⟨0, 0⟩ innerPiece266 innerPiece267
private theorem innerPiece269 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece270 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece268 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨634967965041, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨634967965041, 654209418527⟩ ⟨0, 0⟩ innerPiece269 innerPiece270
private theorem innerPiece264 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (634967965041) (654209418527) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece265 innerPiece268
private theorem innerPiece271 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece263 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨615726511555, 654209418527⟩ ⟨0, 0⟩ innerPiece264 innerPiece271
private theorem innerPiece275 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece276 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece274 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨654209418527, 673450872013⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨654209418527, 673450872013⟩ ⟨0, 0⟩ innerPiece275 innerPiece276
private theorem innerPiece278 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece279 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece277 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨673450872013, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨673450872013, 692692325499⟩ ⟨0, 0⟩ innerPiece278 innerPiece279
private theorem innerPiece273 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (654209418527) (673450872013) (692692325499) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece274 innerPiece277
private theorem innerPiece280 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece272 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨654209418527, 692692325499⟩ ⟨0, 0⟩ innerPiece273 innerPiece280
private theorem innerPiece262 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (654209418527) (692692325499) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece263 innerPiece272
private theorem innerPiece283 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece284 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece282 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨615726511555, 654209418527⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨615726511555, 654209418527⟩ ⟨0, 0⟩ innerPiece283 innerPiece284
private theorem innerPiece286 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece287 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece285 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨654209418527, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨654209418527, 692692325499⟩ ⟨0, 0⟩ innerPiece286 innerPiece287
private theorem innerPiece281 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (654209418527) (692692325499) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece282 innerPiece285
private theorem innerPiece261 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨615726511555, 692692325499⟩ ⟨0, 0⟩ innerPiece262 innerPiece281
private theorem innerPiece293 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece294 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece292 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨692692325499, 711933778985⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨692692325499, 711933778985⟩ ⟨0, 0⟩ innerPiece293 innerPiece294
private theorem innerPiece296 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece297 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece295 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨711933778985, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨711933778985, 731175232471⟩ ⟨0, 0⟩ innerPiece296 innerPiece297
private theorem innerPiece291 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (692692325499) (711933778985) (731175232471) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece292 innerPiece295
private theorem innerPiece298 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece290 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨692692325499, 731175232471⟩ ⟨0, 0⟩ innerPiece291 innerPiece298
private theorem innerPiece302 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece303 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece301 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨731175232471, 750416685957⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨731175232471, 750416685957⟩ ⟨0, 0⟩ innerPiece302 innerPiece303
private theorem innerPiece305 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece306 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece304 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨750416685957, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨750416685957, 769658139443⟩ ⟨0, 0⟩ innerPiece305 innerPiece306
private theorem innerPiece300 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (731175232471) (750416685957) (769658139443) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece301 innerPiece304
private theorem innerPiece307 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece299 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨731175232471, 769658139443⟩ ⟨0, 0⟩ innerPiece300 innerPiece307
private theorem innerPiece289 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (692692325499) (731175232471) (769658139443) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece290 innerPiece299
private theorem innerPiece310 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece311 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece309 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨692692325499, 731175232471⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨692692325499, 731175232471⟩ ⟨0, 0⟩ innerPiece310 innerPiece311
private theorem innerPiece313 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece314 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece312 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨731175232471, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨731175232471, 769658139443⟩ ⟨0, 0⟩ innerPiece313 innerPiece314
private theorem innerPiece308 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (692692325499) (731175232471) (769658139443) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece309 innerPiece312
private theorem innerPiece288 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨692692325499, 769658139443⟩ ⟨0, 0⟩ innerPiece289 innerPiece308
private theorem innerPiece260 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (692692325499) (769658139443) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece261 innerPiece288
private theorem innerPiece317 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece318 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece316 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨615726511555, 692692325499⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨615726511555, 692692325499⟩ ⟨0, 0⟩ innerPiece317 innerPiece318
private theorem innerPiece320 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece321 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece319 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨692692325499, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨692692325499, 769658139443⟩ ⟨0, 0⟩ innerPiece320 innerPiece321
private theorem innerPiece315 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (692692325499) (769658139443) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece316 innerPiece319
private theorem innerPiece259 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨615726511555, 769658139443⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨615726511555, 769658139443⟩ ⟨0, 0⟩ innerPiece260 innerPiece315
private theorem innerPiece329 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece330 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece328 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨769658139443, 788899592929⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨769658139443, 788899592929⟩ ⟨0, 0⟩ innerPiece329 innerPiece330
private theorem innerPiece332 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece333 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece331 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨788899592929, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨788899592929, 808141046415⟩ ⟨0, 0⟩ innerPiece332 innerPiece333
private theorem innerPiece327 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (769658139443) (788899592929) (808141046415) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece328 innerPiece331
private theorem innerPiece334 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece326 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨769658139443, 808141046415⟩ ⟨0, 0⟩ innerPiece327 innerPiece334
private theorem innerPiece338 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece339 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece337 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨808141046415, 827382499901⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨808141046415, 827382499901⟩ ⟨0, 0⟩ innerPiece338 innerPiece339
private theorem innerPiece341 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece342 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece340 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨827382499901, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨827382499901, 846623953387⟩ ⟨0, 0⟩ innerPiece341 innerPiece342
private theorem innerPiece336 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (808141046415) (827382499901) (846623953387) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece337 innerPiece340
private theorem innerPiece343 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece335 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨808141046415, 846623953387⟩ ⟨0, 0⟩ innerPiece336 innerPiece343
private theorem innerPiece325 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (769658139443) (808141046415) (846623953387) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece326 innerPiece335
private theorem innerPiece346 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece347 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece345 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨769658139443, 808141046415⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨769658139443, 808141046415⟩ ⟨0, 0⟩ innerPiece346 innerPiece347
private theorem innerPiece349 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece350 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece348 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨808141046415, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨808141046415, 846623953387⟩ ⟨0, 0⟩ innerPiece349 innerPiece350
private theorem innerPiece344 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (769658139443) (808141046415) (846623953387) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece345 innerPiece348
private theorem innerPiece324 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨769658139443, 846623953387⟩ ⟨0, 0⟩ innerPiece325 innerPiece344
private theorem innerPiece356 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece357 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece355 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨846623953387, 865865406873⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨846623953387, 865865406873⟩ ⟨0, 0⟩ innerPiece356 innerPiece357
private theorem innerPiece359 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece360 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece358 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨865865406873, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨865865406873, 885106860359⟩ ⟨0, 0⟩ innerPiece359 innerPiece360
private theorem innerPiece354 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (846623953387) (865865406873) (885106860359) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece355 innerPiece358
private theorem innerPiece361 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece353 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨846623953387, 885106860359⟩ ⟨0, 0⟩ innerPiece354 innerPiece361
private theorem innerPiece365 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece366 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece364 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨885106860359, 904348313845⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨885106860359, 904348313845⟩ ⟨0, 0⟩ innerPiece365 innerPiece366
private theorem innerPiece368 : HasBounds .innerCurvature (RectB ⟨-140737488356, -123145302312⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece369 : HasBounds .innerCurvature (RectB ⟨-123145302312, -105553116267⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece367 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨904348313845, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-123145302312) (-105553116267) ⟨904348313845, 923589767332⟩ ⟨0, 0⟩ innerPiece368 innerPiece369
private theorem innerPiece363 : HasBounds .innerCurvature (RectB ⟨-140737488356, -105553116267⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (885106860359) (904348313845) (923589767332) ⟨-140737488356, -105553116267⟩ ⟨0, 0⟩ innerPiece364 innerPiece367
private theorem innerPiece370 : HasBounds .innerCurvature (RectB ⟨-105553116267, -70368744178⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece362 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-105553116267) (-70368744178) ⟨885106860359, 923589767332⟩ ⟨0, 0⟩ innerPiece363 innerPiece370
private theorem innerPiece352 : HasBounds .innerCurvature (RectB ⟨-140737488356, -70368744178⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (846623953387) (885106860359) (923589767332) ⟨-140737488356, -70368744178⟩ ⟨0, 0⟩ innerPiece353 innerPiece362
private theorem innerPiece373 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece374 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece372 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨846623953387, 885106860359⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨846623953387, 885106860359⟩ ⟨0, 0⟩ innerPiece373 innerPiece374
private theorem innerPiece376 : HasBounds .innerCurvature (RectB ⟨-70368744178, -35184372089⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece377 : HasBounds .innerCurvature (RectB ⟨-35184372089, 0⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece375 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨885106860359, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-70368744178) (-35184372089) (0) ⟨885106860359, 923589767332⟩ ⟨0, 0⟩ innerPiece376 innerPiece377
private theorem innerPiece371 : HasBounds .innerCurvature (RectB ⟨-70368744178, 0⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (846623953387) (885106860359) (923589767332) ⟨-70368744178, 0⟩ ⟨0, 0⟩ innerPiece372 innerPiece375
private theorem innerPiece351 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (-70368744178) (0) ⟨846623953387, 923589767332⟩ ⟨0, 0⟩ innerPiece352 innerPiece371
private theorem innerPiece323 : HasBounds .innerCurvature (RectB ⟨-140737488356, 0⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (769658139443) (846623953387) (923589767332) ⟨-140737488356, 0⟩ ⟨0, 0⟩ innerPiece324 innerPiece351
private theorem innerPiece380 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece381 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece379 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨769658139443, 846623953387⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨769658139443, 846623953387⟩ ⟨0, 0⟩ innerPiece380 innerPiece381
private theorem innerPiece383 : HasBounds .innerCurvature (RectB ⟨0, 70368744178⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece384 : HasBounds .innerCurvature (RectB ⟨70368744178, 140737488356⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem innerPiece382 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨846623953387, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (0) (70368744178) (140737488356) ⟨846623953387, 923589767332⟩ ⟨0, 0⟩ innerPiece383 innerPiece384
private theorem innerPiece378 : HasBounds .innerCurvature (RectB ⟨0, 140737488356⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (769658139443) (846623953387) (923589767332) ⟨0, 140737488356⟩ ⟨0, 0⟩ innerPiece379 innerPiece382
private theorem innerPiece322 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨769658139443, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis0 .innerCurvature (-140737488356) (0) (140737488356) ⟨769658139443, 923589767332⟩ ⟨0, 0⟩ innerPiece323 innerPiece378
theorem innerPiece258 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨615726511555, 923589767332⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (769658139443) (923589767332) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece259 innerPiece322

end Tridisk.Certificates.TriangleDerivativeChecks
