import Tridisk.Certificates.PinnedSliceReplayLinkedRows

namespace Tridisk.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_00 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 0 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_01 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 40 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_02 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 80 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_03 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 120 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_04 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 160 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_05 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 200 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_06 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 240 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_07 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 280 40 = true := by
  decide +kernel

end Tridisk.Certificates
