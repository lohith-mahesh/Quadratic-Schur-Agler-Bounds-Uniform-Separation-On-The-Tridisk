import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayLeftLeft
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 9948381208116⟩]
private def boxXLLL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 8862063719873⟩]
private def boxXLLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 8862063719873⟩]
private def boxXLLLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 8862063719873⟩]
private def boxXLLR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨8862063719873, 9948381208116⟩]
private def boxXLLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨8862063719873, 9948381208116⟩]
private def boxXLLRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨8862063719873, 9948381208116⟩]

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLL : acceptedLeaves test 29 boxXLLL = some 13 := by
  have h : accept test boxXLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLL false = boxXLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLL true = boxXLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLL)
    (by rw [hr]; exact leavesXLLLR)

private theorem leavesXLLR : acceptedLeaves test 29 boxXLLR = some 16 := by
  have h : accept test boxXLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLR false = boxXLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLR true = boxXLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRL)
    (by rw [hr]; exact leavesXLLRR)

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 29 := by
  have h : accept test boxXLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLL false = boxXLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLL true = boxXLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLL)
    (by rw [hr]; exact leavesXLLR)

theorem count :
    acceptedLeaves .monotonicity 30 ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨7775746231631, 9948381208116⟩] = some 29 :=
  leavesXLL

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayLeftLeft
