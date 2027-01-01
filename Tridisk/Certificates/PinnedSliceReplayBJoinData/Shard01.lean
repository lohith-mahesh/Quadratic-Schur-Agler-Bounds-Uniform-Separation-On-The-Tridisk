import Tridisk.Certificates.PinnedSliceReplayLinkedRows

namespace Tridisk.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_08 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 320 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_09 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 360 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_10 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 400 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_11 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 440 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_12 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 480 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_13 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 520 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_14 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 560 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_15 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 600 40 = true := by
  decide +kernel

end Tridisk.Certificates
