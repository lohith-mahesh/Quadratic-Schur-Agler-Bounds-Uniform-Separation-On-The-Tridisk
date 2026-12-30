import Tridisk.FreeCoordinate.LaurentShapeReplay

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chunk1_error : rowsAbsSum scaledPin sosFactor laurentChunk1 = 403179348829 := by
  decide +kernel

end Tridisk.FreeCoordinate
