import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightLeftRight
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRLRLLL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRLLR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRLRL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRLRR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRRLL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRRLR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRRRL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRRRR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRLL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩]

private theorem leavesXRRLRLLL : acceptedLeaves test 25 boxXRRLRLLL = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRLLR : acceptedLeaves test 25 boxXRRLRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRLRL : acceptedLeaves test 25 boxXRRLRLRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRLRR : acceptedLeaves test 25 boxXRRLRLRR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRRLL : acceptedLeaves test 25 boxXRRLRRLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRRLR : acceptedLeaves test 25 boxXRRLRRLR = some 7 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRRRL : acceptedLeaves test 25 boxXRRLRRRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRRRR : acceptedLeaves test 25 boxXRRLRRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLRLL : acceptedLeaves test 26 boxXRRLRLL = some 10 := by
  have h : accept test boxXRRLRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRLL false = boxXRRLRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRLL true = boxXRRLRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRLLL)
    (by rw [hr]; exact leavesXRRLRLLR)

private theorem leavesXRRLRLR : acceptedLeaves test 26 boxXRRLRLR = some 13 := by
  have h : accept test boxXRRLRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRLR false = boxXRRLRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRLR true = boxXRRLRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRLRL)
    (by rw [hr]; exact leavesXRRLRLRR)

private theorem leavesXRRLRRL : acceptedLeaves test 26 boxXRRLRRL = some 15 := by
  have h : accept test boxXRRLRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRRL false = boxXRRLRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRRL true = boxXRRLRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRRLL)
    (by rw [hr]; exact leavesXRRLRRLR)

private theorem leavesXRRLRRR : acceptedLeaves test 26 boxXRRLRRR = some 16 := by
  have h : accept test boxXRRLRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRRR false = boxXRRLRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRRR true = boxXRRLRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRRRL)
    (by rw [hr]; exact leavesXRRLRRRR)

private theorem leavesXRRLRL : acceptedLeaves test 27 boxXRRLRL = some 23 := by
  have h : accept test boxXRRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRL false = boxXRRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRL true = boxXRRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRLL)
    (by rw [hr]; exact leavesXRRLRLR)

private theorem leavesXRRLRR : acceptedLeaves test 27 boxXRRLRR = some 31 := by
  have h : accept test boxXRRLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLRR false = boxXRRLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLRR true = boxXRRLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRRL)
    (by rw [hr]; exact leavesXRRLRRR)

private theorem leavesXRRLR : acceptedLeaves test 28 boxXRRLR = some 54 := by
  have h : accept test boxXRRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLR false = boxXRRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLR true = boxXRRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLRL)
    (by rw [hr]; exact leavesXRRLRR)

theorem count : acceptedLeaves .monotonicity 28 ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩] = some 54 := leavesXRRLR

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightLeftRight
