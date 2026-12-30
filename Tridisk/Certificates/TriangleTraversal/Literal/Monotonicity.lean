import Tridisk.Certificates.TriangleTraversal.Join
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightRight

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplay
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxX : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 16466286137574⟩]
private def boxXL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 12121016184602⟩]
private def boxXLL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 9948381208116⟩]
private def boxXLR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 12121016184602⟩]
private def boxXR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 16466286137574⟩]
private def boxXRL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 14293651161088⟩]
private def boxXRR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 16466286137574⟩]

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 29 := by
  exact MonotonicityReplayLeftLeft.count

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 33 := by
  exact MonotonicityReplayLeftRight.count

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 112 := by
  exact MonotonicityReplayRightLeft.count

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 255 := by
  exact MonotonicityReplayRightRight.count

private theorem leavesXL : acceptedLeaves test 31 boxXL = some 62 := by
  have h : accept test boxXL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXL false = boxXLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXL true = boxXLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLL)
    (by rw [hr]; exact leavesXLR)

private theorem leavesXR : acceptedLeaves test 31 boxXR = some 367 := by
  have h : accept test boxXR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXR false = boxXRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXR true = boxXRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRL)
    (by rw [hr]; exact leavesXRR)

private theorem leavesX : acceptedLeaves test 32 boxX = some 429 := by
  have h : accept test boxX = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxX false = boxXL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxX true = boxXR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXL)
    (by rw [hr]; exact leavesXR)

theorem count : check .monotonicity = some 429 := by
  have h : initialBox test = boxX := by
    funext j
    fin_cases j <;> rfl
  change acceptedLeaves test 32 (initialBox test) = _
  rw [h]
  exact leavesX

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplay
