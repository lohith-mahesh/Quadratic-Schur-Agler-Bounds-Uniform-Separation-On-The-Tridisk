import Tridisk.Certificates.PinnedSliceReplayLinkedRows

namespace Tridisk.Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_00 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 0 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_01 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 40 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_02 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 80 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_03 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 120 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_04 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 160 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_05 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 200 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayMClosed_06 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat 240 40 = true := by
  decide +kernel

end Tridisk.Certificates
