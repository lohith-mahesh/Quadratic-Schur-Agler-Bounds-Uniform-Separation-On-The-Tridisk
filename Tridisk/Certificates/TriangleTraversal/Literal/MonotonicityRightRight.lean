import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightRightLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightRightLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightRightRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.MonotonicityRightRightRightRight
import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRight
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩]
private def boxXRRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩]
private def boxXRRRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩]
private def boxXRRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩]
private def boxXRRL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩]
private def boxXRRR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩]
private def boxXRR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 16466286137574⟩]

private theorem leavesXRRLL : acceptedLeaves test 28 boxXRRLL = some 64 := by
  exact MonotonicityReplayRightRightLeftLeft.count

private theorem leavesXRRLR : acceptedLeaves test 28 boxXRRLR = some 54 := by
  exact MonotonicityReplayRightRightLeftRight.count

private theorem leavesXRRRL : acceptedLeaves test 28 boxXRRRL = some 73 := by
  exact MonotonicityReplayRightRightRightLeft.count

private theorem leavesXRRRR : acceptedLeaves test 28 boxXRRRR = some 64 := by
  exact MonotonicityReplayRightRightRightRight.count

private theorem leavesXRRL : acceptedLeaves test 29 boxXRRL = some 118 := by
  have h : accept test boxXRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRL false = boxXRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRL true = boxXRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLL)
    (by rw [hr]; exact leavesXRRLR)

private theorem leavesXRRR : acceptedLeaves test 29 boxXRRR = some 137 := by
  have h : accept test boxXRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRR false = boxXRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRR true = boxXRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRL)
    (by rw [hr]; exact leavesXRRRR)

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 255 := by
  have h : accept test boxXRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRR false = boxXRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRR true = boxXRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRL)
    (by rw [hr]; exact leavesXRRR)

theorem count :
    acceptedLeaves .monotonicity 30 ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 16466286137574⟩] = some 255 :=
  leavesXRR

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRight
