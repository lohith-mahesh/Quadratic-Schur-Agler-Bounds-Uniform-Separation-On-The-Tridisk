import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayRightLeft
private def test : Test := .innerCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨615726511555, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨654209418527, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨692692325499, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨731175232471, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLR : Box 3 := ![⟨0, 140737488356⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨769658139443, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLRLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨808141046415, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨846623953387, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLRLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨885106860359, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRR : Box 3 := ![⟨0, 140737488356⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]

private theorem leavesXRLLLLLL : acceptedLeaves test 25 boxXRLLLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLLLR : acceptedLeaves test 25 boxXRLLLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLRLL : acceptedLeaves test 25 boxXRLLLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLRLR : acceptedLeaves test 25 boxXRLLLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLLL : acceptedLeaves test 25 boxXRLRLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLLR : acceptedLeaves test 25 boxXRLRLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRLL : acceptedLeaves test 25 boxXRLRLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRLR : acceptedLeaves test 25 boxXRLRLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLLL : acceptedLeaves test 26 boxXRLLLLL = some 10 := by
  have h : accept test boxXRLLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLLLL false = boxXRLLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLLLL true = boxXRLLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLLLLL)
    (by rw [hr]; exact leavesXRLLLLLR)

private theorem leavesXRLLLLR : acceptedLeaves test 26 boxXRLLLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLRL : acceptedLeaves test 26 boxXRLLLRL = some 10 := by
  have h : accept test boxXRLLLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLLLRL false = boxXRLLLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLLLRL true = boxXRLLLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLLLRLL)
    (by rw [hr]; exact leavesXRLLLRLR)

private theorem leavesXRLLLRR : acceptedLeaves test 26 boxXRLLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLLL : acceptedLeaves test 26 boxXRLRLLL = some 10 := by
  have h : accept test boxXRLRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXRLRLLL false = boxXRLRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXRLRLLL true = boxXRLRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRLRLLLL)
    (by rw [hr]; exact leavesXRLRLLLR)

private theorem leavesXRLRLLR : acceptedLeaves test 26 boxXRLRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRLRL : acceptedLeaves test 26 boxXRLRLRL = some 10 := by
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

private theorem leavesXRLRLRR : acceptedLeaves test 26 boxXRLRLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLLLL : acceptedLeaves test 27 boxXRLLLL = some 14 := by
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

private theorem leavesXRLLLR : acceptedLeaves test 27 boxXRLLLR = some 14 := by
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

private theorem leavesXRLRLL : acceptedLeaves test 27 boxXRLRLL = some 14 := by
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

private theorem leavesXRLRLR : acceptedLeaves test 27 boxXRLRLR = some 14 := by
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

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 28 := by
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

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 28 := by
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

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXRLL : acceptedLeaves test 29 boxXRLL = some 32 := by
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

private theorem leavesXRLR : acceptedLeaves test 29 boxXRLR = some 32 := by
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

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 64 := by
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
    acceptedLeaves .innerCurvature 30 ![⟨(-140737488356), 140737488356⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩] = some 64 :=
  leavesXRL

end Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayRightLeft
