import Tridisk.FreeCoordinate.FourContactJetBlocks

namespace Tridisk.FreeCoordinate.FourContact

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exactJetBlock_accepted3 : exactJetBlockCheck 3 = true := by
  decide +kernel

end Tridisk.FreeCoordinate.FourContact
