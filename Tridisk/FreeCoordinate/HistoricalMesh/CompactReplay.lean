import Tridisk.FreeCoordinate.HistoricalMesh.IntervalChecker

/-! Shared, kernel-proved join operation for chunked exact replay. -/
namespace Tridisk.FreeCoordinate.HistoricalMesh

theorem acceptSplit (b : Box) (axis : Nat) (lt rt : Hint)
    (hl : checkHint (left b axis) lt = true)
    (hr : checkHint (right b axis) rt = true) :
    checkHint b (.split axis lt rt) = true := by
  change (checkHint (left b axis) lt && checkHint (right b axis) rt) = true
  rw [hl, hr] <;> rfl

end Tridisk.FreeCoordinate.HistoricalMesh
