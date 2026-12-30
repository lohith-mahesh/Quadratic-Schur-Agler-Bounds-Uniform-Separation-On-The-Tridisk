import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayRightRight
private def test : Test := .innerCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨923589767332, 962072674304⟩, ⟨0, 0⟩]
private def boxXRRLLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨962072674304, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨1000555581276, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRRLLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨1039038488248, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLR : Box 3 := ![⟨0, 140737488356⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRR : Box 3 := ![⟨0, 140737488356⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXRRLLLLL : acceptedLeaves test 25 boxXRRLLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLLR : acceptedLeaves test 25 boxXRRLLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRLL : acceptedLeaves test 25 boxXRRLLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRLR : acceptedLeaves test 25 boxXRRLLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLLL : acceptedLeaves test 26 boxXRRLLLL = some 10 := by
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

private theorem leavesXRRLLLR : acceptedLeaves test 26 boxXRRLLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLRL : acceptedLeaves test 26 boxXRRLLRL = some 10 := by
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

private theorem leavesXRRLLRR : acceptedLeaves test 26 boxXRRLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLL : acceptedLeaves test 26 boxXRRRLLL = some 9 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLLR : acceptedLeaves test 26 boxXRRRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRL : acceptedLeaves test 26 boxXRRRLRL = some 6 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRLRR : acceptedLeaves test 26 boxXRRRLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRLLL : acceptedLeaves test 27 boxXRRLLL = some 14 := by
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

private theorem leavesXRRLLR : acceptedLeaves test 27 boxXRRLLR = some 14 := by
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

private theorem leavesXRRRLL : acceptedLeaves test 27 boxXRRRLL = some 13 := by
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

private theorem leavesXRRRLR : acceptedLeaves test 27 boxXRRRLR = some 10 := by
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

private theorem leavesXRRLL : acceptedLeaves test 28 boxXRRLL = some 28 := by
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

private theorem leavesXRRLR : acceptedLeaves test 28 boxXRRLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRRL : acceptedLeaves test 28 boxXRRRL = some 23 := by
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

private theorem leavesXRRRR : acceptedLeaves test 28 boxXRRRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRRL : acceptedLeaves test 29 boxXRRL = some 32 := by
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

private theorem leavesXRRR : acceptedLeaves test 29 boxXRRR = some 27 := by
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

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 59 := by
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
    acceptedLeaves .innerCurvature 30 ![⟨(-140737488356), 140737488356⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩] = some 59 :=
  leavesXRR

end Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayRightRight
