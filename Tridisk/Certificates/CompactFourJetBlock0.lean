import Tridisk.Certificates.CompactFourJetData

namespace Tridisk.Certificates.CompactFourJet

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem compactBlockAccepted0 : checkBlock 0 = true := by
  decide +kernel

end Tridisk.Certificates.CompactFourJet
