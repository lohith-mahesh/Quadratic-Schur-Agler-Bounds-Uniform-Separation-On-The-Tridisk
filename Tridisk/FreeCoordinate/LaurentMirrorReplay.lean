import Tridisk.Certificates.LaurentMirror
import Tridisk.FreeCoordinate.LaurentErrorChunk0
import Tridisk.FreeCoordinate.LaurentErrorChunk1
import Tridisk.FreeCoordinate.LaurentErrorChunk2
import Tridisk.FreeCoordinate.LaurentErrorChunk3

/-! Only one half of the Fourier residual requires integer arithmetic:
the reflected half has the same absolute sum. -/

namespace Tridisk.FreeCoordinate

open Certificates.LaurentSquares

deriving instance DecidableEq for Row

def negativeLaurentRows : List (Row 9 35) :=
  laurentChunk0 ++ laurentChunk1 ++ laurentChunk2 ++ laurentChunk3 ++ laurentChunk4.take 10

def zeroLaurentRow : Row 9 35 := laurentChunk4.get ⟨10, by decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem laurentRows_reflect :
    laurentRows = negativeLaurentRows ++ [zeroLaurentRow] ++ negativeLaurentRows.reverse.map mirrorRow := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem negative_tail_error :
    rowsAbsSum scaledPin sosFactor (laurentChunk4.take 10) = 211828337555 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem zero_row_error :
    rowsAbsSum scaledPin sosFactor [zeroLaurentRow] = 222242404622 := by
  decide +kernel

theorem laurentRows_absSum : rowsAbsSum scaledPin sosFactor laurentRows = 3388971436958 := by
  have hadd (a b : List (Row 9 35)) :
      rowsAbsSum scaledPin sosFactor (a ++ b) =
        rowsAbsSum scaledPin sosFactor a + rowsAbsSum scaledPin sosFactor b := by
    simp [rowsAbsSum, List.sum_append]
  simp only [laurentRows_reflect, hadd, rowsAbsSum_mirror_reverse, negativeLaurentRows, zero_row_error,
    chunk0_error, chunk1_error, chunk2_error, chunk3_error, negative_tail_error]
  norm_num

end Tridisk.FreeCoordinate
