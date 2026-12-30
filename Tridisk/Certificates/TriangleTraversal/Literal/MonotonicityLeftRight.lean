import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayLeftRight
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 12121016184602⟩]
private def boxXLRL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 11034698696359⟩]
private def boxXLRLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 11034698696359⟩]
private def boxXLRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 11034698696359⟩]
private def boxXLRR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨11034698696359, 12121016184602⟩]
private def boxXLRRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨11034698696359, 12121016184602⟩]
private def boxXLRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨11034698696359, 12121016184602⟩]

private theorem leavesXLRLL : acceptedLeaves test 28 boxXLRLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLR : acceptedLeaves test 28 boxXLRLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRL : acceptedLeaves test 28 boxXLRRL = some 9 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRR : acceptedLeaves test 28 boxXLRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRL : acceptedLeaves test 29 boxXLRL = some 16 := by
  have h : accept test boxXLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRL false = boxXLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRL true = boxXLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLL)
    (by rw [hr]; exact leavesXLRLR)

private theorem leavesXLRR : acceptedLeaves test 29 boxXLRR = some 17 := by
  have h : accept test boxXLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRR false = boxXLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRR true = boxXLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRL)
    (by rw [hr]; exact leavesXLRRR)

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 33 := by
  have h : accept test boxXLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLR false = boxXLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLR true = boxXLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRL)
    (by rw [hr]; exact leavesXLRR)

theorem count :
    acceptedLeaves .monotonicity 30 ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨9948381208116, 12121016184602⟩] = some 33 :=
  leavesXLR

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayLeftRight
