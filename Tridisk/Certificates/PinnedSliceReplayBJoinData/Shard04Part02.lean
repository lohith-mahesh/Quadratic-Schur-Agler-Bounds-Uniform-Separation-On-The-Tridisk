import Tridisk.Certificates.PinnedSliceReplayLinkedRows

/-! One batch of the exact pinned-slice join checks. -/

namespace Tridisk.Certificates

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_36 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 1440 40 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem pinnedSliceReplayBClosed_37 :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat 1480 40 = true := by
  decide +kernel

end Tridisk.Certificates
