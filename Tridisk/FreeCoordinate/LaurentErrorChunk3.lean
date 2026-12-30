import Tridisk.FreeCoordinate.LaurentShapeReplay

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chunk3_error : rowsAbsSum scaledPin sosFactor laurentChunk3 = 327574971164 := by
  decide +kernel

end Tridisk.FreeCoordinate
