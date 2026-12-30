import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightRightRight
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRRRLLL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRLLR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRLRL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRLRR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRRLL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRRLR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRRRL : Box 3 := ![⟨11945094324158, 12270549765980⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRRRR : Box 3 := ![⟨12270549765980, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRLL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 15923127393452⟩]
private def boxXRRRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15923127393452, 16466286137574⟩]
private def boxXRRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩]

private theorem leavesXRRRRLLL : acceptedLeaves test 25 boxXRRRRLLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRLLR : acceptedLeaves test 25 boxXRRRRLLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRLRL : acceptedLeaves test 25 boxXRRRRLRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRLRR : acceptedLeaves test 25 boxXRRRRLRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRRLL : acceptedLeaves test 25 boxXRRRRRLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRRLR : acceptedLeaves test 25 boxXRRRRRLR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRRRL : acceptedLeaves test 25 boxXRRRRRRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRRRR : acceptedLeaves test 25 boxXRRRRRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRRLL : acceptedLeaves test 26 boxXRRRRLL = some 16 := by
  have h : accept test boxXRRRRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRLL false = boxXRRRRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRLL true = boxXRRRRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRLLL)
    (by rw [hr]; exact leavesXRRRRLLR)

private theorem leavesXRRRRLR : acceptedLeaves test 26 boxXRRRRLR = some 16 := by
  have h : accept test boxXRRRRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRLR false = boxXRRRRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRLR true = boxXRRRRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRLRL)
    (by rw [hr]; exact leavesXRRRRLRR)

private theorem leavesXRRRRRL : acceptedLeaves test 26 boxXRRRRRL = some 16 := by
  have h : accept test boxXRRRRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRRL false = boxXRRRRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRRL true = boxXRRRRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRRLL)
    (by rw [hr]; exact leavesXRRRRRLR)

private theorem leavesXRRRRRR : acceptedLeaves test 26 boxXRRRRRR = some 16 := by
  have h : accept test boxXRRRRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRRR false = boxXRRRRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRRR true = boxXRRRRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRRRL)
    (by rw [hr]; exact leavesXRRRRRRR)

private theorem leavesXRRRRL : acceptedLeaves test 27 boxXRRRRL = some 32 := by
  have h : accept test boxXRRRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRL false = boxXRRRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRL true = boxXRRRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRLL)
    (by rw [hr]; exact leavesXRRRRLR)

private theorem leavesXRRRRR : acceptedLeaves test 27 boxXRRRRR = some 32 := by
  have h : accept test boxXRRRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRRR false = boxXRRRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRRR true = boxXRRRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRRL)
    (by rw [hr]; exact leavesXRRRRRR)

private theorem leavesXRRRR : acceptedLeaves test 28 boxXRRRR = some 64 := by
  have h : accept test boxXRRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRRRR false = boxXRRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRRRR true = boxXRRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRRRRL)
    (by rw [hr]; exact leavesXRRRRR)

theorem count : acceptedLeaves .monotonicity 28 ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨15379968649331, 16466286137574⟩] = some 64 := leavesXRRRR

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightRightRightRight
