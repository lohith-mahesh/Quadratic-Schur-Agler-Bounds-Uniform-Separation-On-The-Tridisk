import Tridisk.FreeCoordinate.LaurentShapeReplay

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chunk2_error : rowsAbsSum scaledPin sosFactor laurentChunk2 = 474551923100 := by
  decide +kernel

end Tridisk.FreeCoordinate
