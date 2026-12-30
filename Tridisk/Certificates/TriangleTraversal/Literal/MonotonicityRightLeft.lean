import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightLeft
private def test : Test := .monotonicity
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 14293651161088⟩]
private def boxXRLL : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 13207333672845⟩]
private def boxXRLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 13207333672845⟩]
private def boxXRLLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 12664174928723⟩]
private def boxXRLLLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨12121016184602, 12664174928723⟩]
private def boxXRLLLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨12121016184602, 12664174928723⟩]
private def boxXRLLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨12664174928723, 13207333672845⟩]
private def boxXRLLLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨12664174928723, 13207333672845⟩]
private def boxXRLLLRR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨12664174928723, 13207333672845⟩]
private def boxXRLLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 13207333672845⟩]
private def boxXRLLRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 12664174928723⟩]
private def boxXRLLRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12664174928723, 13207333672845⟩]
private def boxXRLR : Box 3 := ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨13207333672845, 14293651161088⟩]
private def boxXRLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨13207333672845, 14293651161088⟩]
private def boxXRLRLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRLLL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRLLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRLLRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRLLRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRLR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRL : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRLL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11294183440515, 11628434975359⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRLR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11294183440515, 11628434975359⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRR : Box 3 := ![⟨11294183440515, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRRL : Box 3 := ![⟨11294183440515, 11619638882336⟩, ⟨11628434975359, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRLRRR : Box 3 := ![⟨11619638882336, 11945094324158⟩, ⟨11628434975359, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨13207333672845, 14293651161088⟩]
private def boxXRLRRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRRLL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRRLR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨13207333672845, 13750492416966⟩]
private def boxXRLRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRRRL : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11294183440515, 11628434975359⟩, ⟨13750492416966, 14293651161088⟩]
private def boxXRLRRRR : Box 3 := ![⟨11945094324158, 12596005207802⟩, ⟨11628434975359, 11962686510203⟩, ⟨13750492416966, 14293651161088⟩]

private theorem leavesXRLRLLRL : acceptedLeaves test 25 boxXRLRLLRL = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLRR : acceptedLeaves test 25 boxXRLRLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRLL : acceptedLeaves test 25 boxXRLRLRLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRLR : acceptedLeaves test 25 boxXRLRLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRRL : acceptedLeaves test 25 boxXRLRLRRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRRR : acceptedLeaves test 25 boxXRLRLRRR = some 7 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLLL : acceptedLeaves test 26 boxXRLLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLLR : acceptedLeaves test 26 boxXRLLLLR = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLRL : acceptedLeaves test 26 boxXRLLLRL = some 7 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLRR : acceptedLeaves test 26 boxXRLLLRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLL : acceptedLeaves test 26 boxXRLRLLL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLR : acceptedLeaves test 26 boxXRLRLLR = some 10 := by
  have h : accept test boxXRLRLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLLR false = boxXRLRLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLLR true = boxXRLRLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLLRL)
    (by rw [hr]; exact leavesXRLRLLRR)

private theorem leavesXRLRLRL : acceptedLeaves test 26 boxXRLRLRL = some 13 := by
  have h : accept test boxXRLRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLRL false = boxXRLRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLRL true = boxXRLRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLRLL)
    (by rw [hr]; exact leavesXRLRLRLR)

private theorem leavesXRLRLRR : acceptedLeaves test 26 boxXRLRLRR = some 15 := by
  have h : accept test boxXRLRLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLRR false = boxXRLRLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLRR true = boxXRLRLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLRRL)
    (by rw [hr]; exact leavesXRLRLRRR)

private theorem leavesXRLRRLL : acceptedLeaves test 26 boxXRLRRLL = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRRLR : acceptedLeaves test 26 boxXRLRRLR = some 7 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRRRL : acceptedLeaves test 26 boxXRLRRRL = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRRRR : acceptedLeaves test 26 boxXRLRRRR = some 8 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLL : acceptedLeaves test 27 boxXRLLLL = some 11 := by
  have h : accept test boxXRLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLLL false = boxXRLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLLL true = boxXRLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLLLL)
    (by rw [hr]; exact leavesXRLLLLR)

private theorem leavesXRLLLR : acceptedLeaves test 27 boxXRLLLR = some 15 := by
  have h : accept test boxXRLLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLLR false = boxXRLLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLLR true = boxXRLLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLLRL)
    (by rw [hr]; exact leavesXRLLLRR)

private theorem leavesXRLLRL : acceptedLeaves test 27 boxXRLLRL = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLRR : acceptedLeaves test 27 boxXRLLRR = some 7 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLL : acceptedLeaves test 27 boxXRLRLL = some 18 := by
  have h : accept test boxXRLRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLL false = boxXRLRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLL true = boxXRLRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLLL)
    (by rw [hr]; exact leavesXRLRLLR)

private theorem leavesXRLRLR : acceptedLeaves test 27 boxXRLRLR = some 28 := by
  have h : accept test boxXRLRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLR false = boxXRLRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLR true = boxXRLRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLRL)
    (by rw [hr]; exact leavesXRLRLRR)

private theorem leavesXRLRRL : acceptedLeaves test 27 boxXRLRRL = some 13 := by
  have h : accept test boxXRLRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRRL false = boxXRLRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRRL true = boxXRLRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRRLL)
    (by rw [hr]; exact leavesXRLRRLR)

private theorem leavesXRLRRR : acceptedLeaves test 27 boxXRLRRR = some 16 := by
  have h : accept test boxXRLRRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRRR false = boxXRLRRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRRR true = boxXRLRRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRRRL)
    (by rw [hr]; exact leavesXRLRRRR)

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 26 := by
  have h : accept test boxXRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLL false = boxXRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLL true = boxXRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLLL)
    (by rw [hr]; exact leavesXRLLLR)

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 11 := by
  have h : accept test boxXRLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLR false = boxXRLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLR true = boxXRLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLRL)
    (by rw [hr]; exact leavesXRLLRR)

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 46 := by
  have h : accept test boxXRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRL false = boxXRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRL true = boxXRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLL)
    (by rw [hr]; exact leavesXRLRLR)

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 29 := by
  have h : accept test boxXRLRR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRR false = boxXRLRRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRR true = boxXRLRRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRRL)
    (by rw [hr]; exact leavesXRLRRR)

private theorem leavesXRLL : acceptedLeaves test 29 boxXRLL = some 37 := by
  have h : accept test boxXRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLL false = boxXRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLL true = boxXRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLL)
    (by rw [hr]; exact leavesXRLLR)

private theorem leavesXRLR : acceptedLeaves test 29 boxXRLR = some 75 := by
  have h : accept test boxXRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLR false = boxXRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLR true = boxXRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRL)
    (by rw [hr]; exact leavesXRLRR)

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 112 := by
  have h : accept test boxXRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRL false = boxXRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRL true = boxXRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLL)
    (by rw [hr]; exact leavesXRLR)

theorem count :
    acceptedLeaves .monotonicity 30 ![⟨11294183440515, 12596005207802⟩, ⟨11294183440515, 11962686510203⟩, ⟨12121016184602, 14293651161088⟩] = some 112 :=
  leavesXRL

end Tridisk.Certificates.TriangleDerivativeChecks.MonotonicityReplayRightLeft
