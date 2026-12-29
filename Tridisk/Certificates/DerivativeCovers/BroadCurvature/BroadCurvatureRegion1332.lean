import Tridisk.Certificates.TriangleDerivativeCover

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem broadPiece1340 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1077521395221, 1087142121964⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1341 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1077521395221, 1087142121964⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1339 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1077521395221, 1087142121964⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1077521395221, 1087142121964⟩ ⟨0, 0⟩ broadPiece1340 broadPiece1341
private theorem broadPiece1343 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1087142121964, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1344 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1087142121964, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1342 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1087142121964, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1087142121964, 1096762848707⟩ ⟨0, 0⟩ broadPiece1343 broadPiece1344
private theorem broadPiece1338 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1087142121964) (1096762848707) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1339 broadPiece1342
private theorem broadPiece1345 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1337 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩ broadPiece1338 broadPiece1345
private theorem broadPiece1349 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1096762848707, 1106383575450⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1350 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1096762848707, 1106383575450⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1348 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1096762848707, 1106383575450⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1096762848707, 1106383575450⟩ ⟨0, 0⟩ broadPiece1349 broadPiece1350
private theorem broadPiece1352 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1106383575450, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1353 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1106383575450, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1351 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1106383575450, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1106383575450, 1116004302193⟩ ⟨0, 0⟩ broadPiece1352 broadPiece1353
private theorem broadPiece1347 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1096762848707) (1106383575450) (1116004302193) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1348 broadPiece1351
private theorem broadPiece1354 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1346 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩ broadPiece1347 broadPiece1354
private theorem broadPiece1336 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1096762848707) (1116004302193) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1337 broadPiece1346
private theorem broadPiece1357 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1358 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1356 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1077521395221, 1096762848707⟩ ⟨0, 0⟩ broadPiece1357 broadPiece1358
private theorem broadPiece1360 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1361 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1359 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1096762848707, 1116004302193⟩ ⟨0, 0⟩ broadPiece1360 broadPiece1361
private theorem broadPiece1355 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1096762848707) (1116004302193) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1356 broadPiece1359
private theorem broadPiece1335 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩ broadPiece1336 broadPiece1355
private theorem broadPiece1367 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1116004302193, 1125625028936⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1368 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1116004302193, 1125625028936⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1366 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1116004302193, 1125625028936⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1116004302193, 1125625028936⟩ ⟨0, 0⟩ broadPiece1367 broadPiece1368
private theorem broadPiece1370 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1125625028936, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1371 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1125625028936, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1369 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1125625028936, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1125625028936, 1135245755679⟩ ⟨0, 0⟩ broadPiece1370 broadPiece1371
private theorem broadPiece1365 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1116004302193) (1125625028936) (1135245755679) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1366 broadPiece1369
private theorem broadPiece1372 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1364 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩ broadPiece1365 broadPiece1372
private theorem broadPiece1376 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1135245755679, 1144866482422⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1377 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1135245755679, 1144866482422⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1375 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1135245755679, 1144866482422⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1135245755679, 1144866482422⟩ ⟨0, 0⟩ broadPiece1376 broadPiece1377
private theorem broadPiece1379 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1144866482422, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1380 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1144866482422, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1378 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1144866482422, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1144866482422, 1154487209165⟩ ⟨0, 0⟩ broadPiece1379 broadPiece1380
private theorem broadPiece1374 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1135245755679) (1144866482422) (1154487209165) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1375 broadPiece1378
private theorem broadPiece1381 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1373 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩ broadPiece1374 broadPiece1381
private theorem broadPiece1363 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1116004302193) (1135245755679) (1154487209165) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1364 broadPiece1373
private theorem broadPiece1384 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1385 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1383 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1116004302193, 1135245755679⟩ ⟨0, 0⟩ broadPiece1384 broadPiece1385
private theorem broadPiece1387 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1388 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1386 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1135245755679, 1154487209165⟩ ⟨0, 0⟩ broadPiece1387 broadPiece1388
private theorem broadPiece1382 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1116004302193) (1135245755679) (1154487209165) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1383 broadPiece1386
private theorem broadPiece1362 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩ broadPiece1363 broadPiece1382
private theorem broadPiece1334 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1116004302193) (1154487209165) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1335 broadPiece1362
private theorem broadPiece1391 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1392 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1390 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1077521395221, 1116004302193⟩ ⟨0, 0⟩ broadPiece1391 broadPiece1392
private theorem broadPiece1394 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1395 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1393 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1116004302193, 1154487209165⟩ ⟨0, 0⟩ broadPiece1394 broadPiece1395
private theorem broadPiece1389 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1116004302193) (1154487209165) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1390 broadPiece1393
private theorem broadPiece1333 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨1077521395221, 1154487209165⟩ ⟨0, 0⟩ broadPiece1334 broadPiece1389
private theorem broadPiece1403 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1154487209165, 1164107935908⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1404 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1154487209165, 1164107935908⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1402 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1154487209165, 1164107935908⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1154487209165, 1164107935908⟩ ⟨0, 0⟩ broadPiece1403 broadPiece1404
private theorem broadPiece1406 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1164107935908, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1407 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1164107935908, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1405 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1164107935908, 1173728662651⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1164107935908, 1173728662651⟩ ⟨0, 0⟩ broadPiece1406 broadPiece1407
private theorem broadPiece1401 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1164107935908) (1173728662651) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1402 broadPiece1405
private theorem broadPiece1408 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1400 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩ broadPiece1401 broadPiece1408
private theorem broadPiece1412 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1173728662651, 1183349389394⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1413 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1173728662651, 1183349389394⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1411 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1173728662651, 1183349389394⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1173728662651, 1183349389394⟩ ⟨0, 0⟩ broadPiece1412 broadPiece1413
private theorem broadPiece1415 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1183349389394, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1416 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1183349389394, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1414 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1183349389394, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1183349389394, 1192970116137⟩ ⟨0, 0⟩ broadPiece1415 broadPiece1416
private theorem broadPiece1410 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1173728662651) (1183349389394) (1192970116137) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1411 broadPiece1414
private theorem broadPiece1417 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1409 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩ broadPiece1410 broadPiece1417
private theorem broadPiece1399 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1173728662651) (1192970116137) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1400 broadPiece1409
private theorem broadPiece1420 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1421 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1419 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1154487209165, 1173728662651⟩ ⟨0, 0⟩ broadPiece1420 broadPiece1421
private theorem broadPiece1423 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1424 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1422 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1173728662651, 1192970116137⟩ ⟨0, 0⟩ broadPiece1423 broadPiece1424
private theorem broadPiece1418 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1173728662651) (1192970116137) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1419 broadPiece1422
private theorem broadPiece1398 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩ broadPiece1399 broadPiece1418
private theorem broadPiece1430 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1192970116137, 1202590842880⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1431 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1192970116137, 1202590842880⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1429 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1192970116137, 1202590842880⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1192970116137, 1202590842880⟩ ⟨0, 0⟩ broadPiece1430 broadPiece1431
private theorem broadPiece1433 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1202590842880, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1434 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1202590842880, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1432 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1202590842880, 1212211569623⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1202590842880, 1212211569623⟩ ⟨0, 0⟩ broadPiece1433 broadPiece1434
private theorem broadPiece1428 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1192970116137) (1202590842880) (1212211569623) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1429 broadPiece1432
private theorem broadPiece1435 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1427 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩ broadPiece1428 broadPiece1435
private theorem broadPiece1439 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1212211569623, 1221832296366⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1440 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1212211569623, 1221832296366⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1438 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1212211569623, 1221832296366⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1212211569623, 1221832296366⟩ ⟨0, 0⟩ broadPiece1439 broadPiece1440
private theorem broadPiece1442 : HasBounds .broadCurvature (RectB ⟨-422212465066, -417264662742⟩ ⟨1221832296366, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1443 : HasBounds .broadCurvature (RectB ⟨-417264662742, -412316860417⟩ ⟨1221832296366, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1441 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1221832296366, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-417264662742) (-412316860417) ⟨1221832296366, 1231453023110⟩ ⟨0, 0⟩ broadPiece1442 broadPiece1443
private theorem broadPiece1437 : HasBounds .broadCurvature (RectB ⟨-422212465066, -412316860417⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1212211569623) (1221832296366) (1231453023110) ⟨-422212465066, -412316860417⟩ ⟨0, 0⟩ broadPiece1438 broadPiece1441
private theorem broadPiece1444 : HasBounds .broadCurvature (RectB ⟨-412316860417, -402421255767⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1436 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-412316860417) (-402421255767) ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩ broadPiece1437 broadPiece1444
private theorem broadPiece1426 : HasBounds .broadCurvature (RectB ⟨-422212465066, -402421255767⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1192970116137) (1212211569623) (1231453023110) ⟨-422212465066, -402421255767⟩ ⟨0, 0⟩ broadPiece1427 broadPiece1436
private theorem broadPiece1447 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1448 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1446 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1192970116137, 1212211569623⟩ ⟨0, 0⟩ broadPiece1447 broadPiece1448
private theorem broadPiece1450 : HasBounds .broadCurvature (RectB ⟨-402421255767, -392525651117⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1451 : HasBounds .broadCurvature (RectB ⟨-392525651117, -382630046467⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1449 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-402421255767) (-392525651117) (-382630046467) ⟨1212211569623, 1231453023110⟩ ⟨0, 0⟩ broadPiece1450 broadPiece1451
private theorem broadPiece1445 : HasBounds .broadCurvature (RectB ⟨-402421255767, -382630046467⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1192970116137) (1212211569623) (1231453023110) ⟨-402421255767, -382630046467⟩ ⟨0, 0⟩ broadPiece1446 broadPiece1449
private theorem broadPiece1425 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-402421255767) (-382630046467) ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩ broadPiece1426 broadPiece1445
private theorem broadPiece1397 : HasBounds .broadCurvature (RectB ⟨-422212465066, -382630046467⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1192970116137) (1231453023110) ⟨-422212465066, -382630046467⟩ ⟨0, 0⟩ broadPiece1398 broadPiece1425
private theorem broadPiece1454 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1455 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1453 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1154487209165, 1192970116137⟩ ⟨0, 0⟩ broadPiece1454 broadPiece1455
private theorem broadPiece1457 : HasBounds .broadCurvature (RectB ⟨-382630046467, -362838837167⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1458 : HasBounds .broadCurvature (RectB ⟨-362838837167, -343047627867⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  coverLeaf _ _ (by decide +kernel)
private theorem broadPiece1456 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-382630046467) (-362838837167) (-343047627867) ⟨1192970116137, 1231453023110⟩ ⟨0, 0⟩ broadPiece1457 broadPiece1458
private theorem broadPiece1452 : HasBounds .broadCurvature (RectB ⟨-382630046467, -343047627867⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1154487209165) (1192970116137) (1231453023110) ⟨-382630046467, -343047627867⟩ ⟨0, 0⟩ broadPiece1453 broadPiece1456
private theorem broadPiece1396 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis0 .broadCurvature (-422212465066) (-382630046467) (-343047627867) ⟨1154487209165, 1231453023110⟩ ⟨0, 0⟩ broadPiece1397 broadPiece1452
theorem broadPiece1332 : HasBounds .broadCurvature (RectB ⟨-422212465066, -343047627867⟩ ⟨1077521395221, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .broadCurvature (1077521395221) (1154487209165) (1231453023110) ⟨-422212465066, -343047627867⟩ ⟨0, 0⟩ broadPiece1333 broadPiece1396

end Tridisk.Certificates.TriangleDerivativeChecks
