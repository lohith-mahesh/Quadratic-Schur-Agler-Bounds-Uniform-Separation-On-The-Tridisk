import Tridisk.Certificates.PinnedSlicePolygonHeaderCheck

/-! One batch of the exact pinned-slice join checks. -/

namespace Tridisk.Certificates

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_38 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 1520 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayPolygonClosed_39 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK 1560 40 = true := by
  decide +kernel

end Tridisk.Certificates
