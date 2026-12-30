import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightRightLeft
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRRLRRLRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11795560742781⟩, ⟨16194706765513, 16466286137574⟩]
private def boxXRRRLRRLRR : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11795560742781, 11962686510203⟩, ⟨16194706765513, 16466286137574⟩]
private def boxXRRRLRRLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16194706765513⟩]
private def boxXRRRLRRLR : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨16194706765513, 16466286137574⟩]
private def boxXRRRLLLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLLLR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLLRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLLRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLRLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLRLR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLRRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLRRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLRR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩]

private theorem leavesXRRRLRRLRL : acceptedLeaves test 23 boxXRRRLRRLRL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRRLRR : acceptedLeaves test 23 boxXRRRLRRLRR = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRRLL : acceptedLeaves test 24 boxXRRRLRRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRRLR : acceptedLeaves test 24 boxXRRRLRRLR = some 11 := by
  have h : accept test boxXRRRLRRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLRRLR false = boxXRRRLRRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLRRLR true = boxXRRRLRRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLRRLRL)
    (by rw [hr]; exact leavesXRRRLRRLRR)

private theorem leavesXRRRLLLL : acceptedLeaves test 25 boxXRRRLLLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLLR : acceptedLeaves test 25 boxXRRRLLLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLRL : acceptedLeaves test 25 boxXRRRLLRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLRR : acceptedLeaves test 25 boxXRRRLLRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRLL : acceptedLeaves test 25 boxXRRRLRLL = some 9 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRLR : acceptedLeaves test 25 boxXRRRLRLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRRL : acceptedLeaves test 25 boxXRRRLRRL = some 16 := by
  have h : accept test boxXRRRLRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLRRL false = boxXRRRLRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLRRL true = boxXRRRLRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLRRLL)
    (by rw [hr]; exact leavesXRRRLRRLR)

private theorem leavesXRRRLRRR : acceptedLeaves test 25 boxXRRRLRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLL : acceptedLeaves test 26 boxXRRRLLL = some 16 := by
  have h : accept test boxXRRRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLLL false = boxXRRRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLLL true = boxXRRRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLLLL)
    (by rw [hr]; exact leavesXRRRLLLR)

private theorem leavesXRRRLLR : acceptedLeaves test 26 boxXRRRLLR = some 16 := by
  have h : accept test boxXRRRLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLLR false = boxXRRRLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLLR true = boxXRRRLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLLRL)
    (by rw [hr]; exact leavesXRRRLLRR)

private theorem leavesXRRRLRL : acceptedLeaves test 26 boxXRRRLRL = some 17 := by
  have h : accept test boxXRRRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLRL false = boxXRRRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLRL true = boxXRRRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLRLL)
    (by rw [hr]; exact leavesXRRRLRLR)

private theorem leavesXRRRLRR : acceptedLeaves test 26 boxXRRRLRR = some 24 := by
  have h : accept test boxXRRRLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLRR false = boxXRRRLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLRR true = boxXRRRLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLRRL)
    (by rw [hr]; exact leavesXRRRLRRR)

private theorem leavesXRRRLL : acceptedLeaves test 27 boxXRRRLL = some 32 := by
  have h : accept test boxXRRRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLL false = boxXRRRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLL true = boxXRRRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLLL)
    (by rw [hr]; exact leavesXRRRLLR)

private theorem leavesXRRRLR : acceptedLeaves test 27 boxXRRRLR = some 41 := by
  have h : accept test boxXRRRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRLR false = boxXRRRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRLR true = boxXRRRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLRL)
    (by rw [hr]; exact leavesXRRRLRR)

private theorem leavesXRRRL : acceptedLeaves test 28 boxXRRRL = some 73 := by
  have h : accept test boxXRRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRL false = boxXRRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRL true = boxXRRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRLL)
    (by rw [hr]; exact leavesXRRRLR)

theorem count : acceptedLeaves .monotonicity 28 ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩] = some 73 := leavesXRRRL

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightRightLeft
