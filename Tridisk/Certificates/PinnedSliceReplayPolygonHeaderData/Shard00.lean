import Tridisk.Certificates.PinnedSlicePolygonHeaderCheck

namespace Tridisk.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_00 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 0 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_01 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 40 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_02 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 80 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_03 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 120 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_04 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 160 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_05 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 200 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_06 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 240 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_07 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 280 40 = true := by
  decide +kernel

end Tridisk.Certificates
