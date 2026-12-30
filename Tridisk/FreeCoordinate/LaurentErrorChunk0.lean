import Tridisk.FreeCoordinate.LaurentShapeReplay

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chunk0_error : rowsAbsSum scaledPin sosFactor laurentChunk0 = 166229935520 := by
  decide +kernel

end Tridisk.FreeCoordinate
