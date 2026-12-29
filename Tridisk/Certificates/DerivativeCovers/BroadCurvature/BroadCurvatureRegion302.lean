import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece309 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece310 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece308 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨230897441832, 240518168575⟩ ⟨0, 0⟩ broadPiece309 broadPiece310
private theorem broadPiece312 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece313 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece311 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨240518168575, 250138895318⟩ ⟨0, 0⟩ broadPiece312 broadPiece313
private theorem broadPiece307 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (240518168575) (250138895318) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece308 broadPiece311
private theorem broadPiece316 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece317 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece315 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨230897441832, 240518168575⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨230897441832, 240518168575⟩ ⟨0, 0⟩ broadPiece316 broadPiece317
private theorem broadPiece319 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece320 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece318 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨240518168575, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨240518168575, 250138895318⟩ ⟨0, 0⟩ broadPiece319 broadPiece320
private theorem broadPiece314 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (240518168575) (250138895318) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece315 broadPiece318
private theorem broadPiece306 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨230897441832, 250138895318⟩ ⟨0, 0⟩ broadPiece307 broadPiece314
private theorem broadPiece324 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece325 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece323 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨250138895318, 259759622061⟩ ⟨0, 0⟩ broadPiece324 broadPiece325
private theorem broadPiece327 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece328 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece326 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨259759622061, 269380348804⟩ ⟨0, 0⟩ broadPiece327 broadPiece328
private theorem broadPiece322 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (250138895318) (259759622061) (269380348804) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece323 broadPiece326
private theorem broadPiece331 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece332 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece330 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨250138895318, 259759622061⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨250138895318, 259759622061⟩ ⟨0, 0⟩ broadPiece331 broadPiece332
private theorem broadPiece334 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece335 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece333 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨259759622061, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨259759622061, 269380348804⟩ ⟨0, 0⟩ broadPiece334 broadPiece335
private theorem broadPiece329 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (250138895318) (259759622061) (269380348804) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece330 broadPiece333
private theorem broadPiece321 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨250138895318, 269380348804⟩ ⟨0, 0⟩ broadPiece322 broadPiece329
private theorem broadPiece305 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (250138895318) (269380348804) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece306 broadPiece321
private theorem broadPiece338 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece339 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece337 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨230897441832, 250138895318⟩ ⟨0, 0⟩ broadPiece338 broadPiece339
private theorem broadPiece341 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece342 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece340 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨250138895318, 269380348804⟩ ⟨0, 0⟩ broadPiece341 broadPiece342
private theorem broadPiece336 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (250138895318) (269380348804) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece337 broadPiece340
private theorem broadPiece304 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨230897441832, 269380348804⟩ ⟨0, 0⟩ broadPiece305 broadPiece336
private theorem broadPiece348 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece349 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece347 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨269380348804, 279001075547⟩ ⟨0, 0⟩ broadPiece348 broadPiece349
private theorem broadPiece351 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece352 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece350 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨279001075547, 288621802290⟩ ⟨0, 0⟩ broadPiece351 broadPiece352
private theorem broadPiece346 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (269380348804) (279001075547) (288621802290) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece347 broadPiece350
private theorem broadPiece355 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece356 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece354 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨269380348804, 279001075547⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨269380348804, 279001075547⟩ ⟨0, 0⟩ broadPiece355 broadPiece356
private theorem broadPiece358 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece359 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece357 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨279001075547, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨279001075547, 288621802290⟩ ⟨0, 0⟩ broadPiece358 broadPiece359
private theorem broadPiece353 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (269380348804) (279001075547) (288621802290) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece354 broadPiece357
private theorem broadPiece345 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨269380348804, 288621802290⟩ ⟨0, 0⟩ broadPiece346 broadPiece353
private theorem broadPiece363 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece364 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece362 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨288621802290, 298242529033⟩ ⟨0, 0⟩ broadPiece363 broadPiece364
private theorem broadPiece366 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece367 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece365 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨298242529033, 307863255777⟩ ⟨0, 0⟩ broadPiece366 broadPiece367
private theorem broadPiece361 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (288621802290) (298242529033) (307863255777) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece362 broadPiece365
private theorem broadPiece370 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece371 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece369 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨288621802290, 298242529033⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨288621802290, 298242529033⟩ ⟨0, 0⟩ broadPiece370 broadPiece371
private theorem broadPiece373 : HasBounds .broadCurvature (RectB ⟨-412316860417, -407369058092⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece374 : HasBounds .broadCurvature (RectB ⟨-407369058092, -402421255767⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece372 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨298242529033, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-412316860417) (-407369058092) (-402421255767) ⟨298242529033, 307863255777⟩ ⟨0, 0⟩ broadPiece373 broadPiece374
private theorem broadPiece368 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (288621802290) (298242529033) (307863255777) ⟨-412316860417, -402421255767⟩ ⟨0, 0⟩ broadPiece369 broadPiece372
private theorem broadPiece360 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨288621802290, 307863255777⟩ ⟨0, 0⟩ broadPiece361 broadPiece368
private theorem broadPiece344 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (269380348804) (288621802290) (307863255777) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece345 broadPiece360
private theorem broadPiece377 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece378 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece376 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨269380348804, 288621802290⟩ ⟨0, 0⟩ broadPiece377 broadPiece378
private theorem broadPiece380 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece381 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece379 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨288621802290, 307863255777⟩ ⟨0, 0⟩ broadPiece380 broadPiece381
private theorem broadPiece375 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (269380348804) (288621802290) (307863255777) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece376 broadPiece379
private theorem broadPiece343 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨269380348804, 307863255777⟩ ⟨0, 0⟩ broadPiece344 broadPiece375
private theorem broadPiece303 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (269380348804) (307863255777) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece304 broadPiece343
private theorem broadPiece385 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨230897441832, 250138895318⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece386 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨250138895318, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece384 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (250138895318) (269380348804) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece385 broadPiece386
private theorem broadPiece387 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece383 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨230897441832, 269380348804⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨230897441832, 269380348804⟩ ⟨0, 0⟩ broadPiece384 broadPiece387
private theorem broadPiece390 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨269380348804, 288621802290⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece391 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨288621802290, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece389 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (269380348804) (288621802290) (307863255777) ⟨-382630046467, -362838837167⟩ ⟨0, 0⟩ broadPiece390 broadPiece391
private theorem broadPiece392 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece388 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨269380348804, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨269380348804, 307863255777⟩ ⟨0, 0⟩ broadPiece389 broadPiece392
private theorem broadPiece382 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (230897441832) (269380348804) (307863255777) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece383 broadPiece388
theorem broadPiece302 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨230897441832, 307863255777⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨230897441832, 307863255777⟩ ⟨0, 0⟩ broadPiece303 broadPiece382

end Tridisk.Certificates.TriangleDerivativeChecks
