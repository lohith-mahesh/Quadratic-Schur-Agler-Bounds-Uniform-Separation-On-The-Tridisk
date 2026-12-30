import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightLeftLeft
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRLLLLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLLLR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLLRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLLRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLRLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLRLR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLRRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLRRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLRR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 14836809905209⟩]
private def boxXRRLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨14836809905209, 15379968649331⟩]
private def boxXRRLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩]

private theorem leavesXRRLLLLL : acceptedLeaves test 25 boxXRRLLLLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLLR : acceptedLeaves test 25 boxXRRLLLLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLRL : acceptedLeaves test 25 boxXRRLLLRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLRR : acceptedLeaves test 25 boxXRRLLLRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRLL : acceptedLeaves test 25 boxXRRLLRLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRLR : acceptedLeaves test 25 boxXRRLLRLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRRL : acceptedLeaves test 25 boxXRRLLRRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRRR : acceptedLeaves test 25 boxXRRLLRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLL : acceptedLeaves test 26 boxXRRLLLL = some 16 := by
  have h : accept test boxXRRLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLLL false = boxXRRLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLLL true = boxXRRLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLLLL)
    (by rw [hr]; exact leavesXRRLLLLR)

private theorem leavesXRRLLLR : acceptedLeaves test 26 boxXRRLLLR = some 16 := by
  have h : accept test boxXRRLLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLLR false = boxXRRLLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLLR true = boxXRRLLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLLRL)
    (by rw [hr]; exact leavesXRRLLLRR)

private theorem leavesXRRLLRL : acceptedLeaves test 26 boxXRRLLRL = some 16 := by
  have h : accept test boxXRRLLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLRL false = boxXRRLLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLRL true = boxXRRLLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLRLL)
    (by rw [hr]; exact leavesXRRLLRLR)

private theorem leavesXRRLLRR : acceptedLeaves test 26 boxXRRLLRR = some 16 := by
  have h : accept test boxXRRLLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLRR false = boxXRRLLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLRR true = boxXRRLLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLRRL)
    (by rw [hr]; exact leavesXRRLLRRR)

private theorem leavesXRRLLL : acceptedLeaves test 27 boxXRRLLL = some 32 := by
  have h : accept test boxXRRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLL false = boxXRRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLL true = boxXRRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLLL)
    (by rw [hr]; exact leavesXRRLLLR)

private theorem leavesXRRLLR : acceptedLeaves test 27 boxXRRLLR = some 32 := by
  have h : accept test boxXRRLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLLR false = boxXRRLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLLR true = boxXRRLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLRL)
    (by rw [hr]; exact leavesXRRLLRR)

private theorem leavesXRRLL : acceptedLeaves test 28 boxXRRLL = some 64 := by
  have h : accept test boxXRRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRLL false = boxXRRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRLL true = boxXRRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRLLL)
    (by rw [hr]; exact leavesXRRLLR)

theorem count : acceptedLeaves .monotonicity 28 ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨14293651161088, 15379968649331⟩] = some 64 := leavesXRRLL

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightLeftLeft
