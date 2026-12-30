import Tridisk.FreeCoordinate.FourContactJetBlocks

namespace Tridisk.FreeCoordinate.FourContact

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exactJetBlock_accepted1 : exactJetBlockCheck 1 = true := by
  decide +kernel

end Tridisk.FreeCoordinate.FourContact
