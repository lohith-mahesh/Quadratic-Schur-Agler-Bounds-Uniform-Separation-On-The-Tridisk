import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayLeftRight
private def test : Test := .innerCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨307863255777, 346346162749⟩, ⟨0, 0⟩]
private def boxXLRLLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨346346162749, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨384829069721, 423311976693⟩, ⟨0, 0⟩]
private def boxXLRLLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨423311976693, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLR : Box 3 := ![⟨0, 140737488356⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨461794883666, 500277790638⟩, ⟨0, 0⟩]
private def boxXLRRLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨500277790638, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨538760697610, 577243604582⟩, ⟨0, 0⟩]
private def boxXLRRLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨577243604582, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRR : Box 3 := ![⟨0, 140737488356⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]

private theorem leavesXLRLLLLL : acceptedLeaves test 25 boxXLRLLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLLLR : acceptedLeaves test 25 boxXLRLLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLRLL : acceptedLeaves test 25 boxXLRLLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLRLR : acceptedLeaves test 25 boxXLRLLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLLLL : acceptedLeaves test 25 boxXLRRLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLLLR : acceptedLeaves test 25 boxXLRRLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLRLL : acceptedLeaves test 25 boxXLRRLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLRLR : acceptedLeaves test 25 boxXLRRLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLLL : acceptedLeaves test 26 boxXLRLLLL = some 10 := by
  have h : accept test boxXLRLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRLLLL false = boxXLRLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRLLLL true = boxXLRLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLLLLL)
    (by rw [hr]; exact leavesXLRLLLLR)

private theorem leavesXLRLLLR : acceptedLeaves test 26 boxXLRLLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLRL : acceptedLeaves test 26 boxXLRLLRL = some 10 := by
  have h : accept test boxXLRLLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRLLRL false = boxXLRLLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRLLRL true = boxXLRLLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLLRLL)
    (by rw [hr]; exact leavesXLRLLRLR)

private theorem leavesXLRLLRR : acceptedLeaves test 26 boxXLRLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLLL : acceptedLeaves test 26 boxXLRRLLL = some 10 := by
  have h : accept test boxXLRRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRRLLL false = boxXLRRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRRLLL true = boxXLRRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRLLLL)
    (by rw [hr]; exact leavesXLRRLLLR)

private theorem leavesXLRRLLR : acceptedLeaves test 26 boxXLRRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRLRL : acceptedLeaves test 26 boxXLRRLRL = some 10 := by
  have h : accept test boxXLRRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRRLRL false = boxXLRRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRRLRL true = boxXLRRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRLRLL)
    (by rw [hr]; exact leavesXLRRLRLR)

private theorem leavesXLRRLRR : acceptedLeaves test 26 boxXLRRLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRLLL : acceptedLeaves test 27 boxXLRLLL = some 14 := by
  have h : accept test boxXLRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRLLL false = boxXLRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRLLL true = boxXLRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLLLL)
    (by rw [hr]; exact leavesXLRLLLR)

private theorem leavesXLRLLR : acceptedLeaves test 27 boxXLRLLR = some 14 := by
  have h : accept test boxXLRLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRLLR false = boxXLRLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRLLR true = boxXLRLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLLRL)
    (by rw [hr]; exact leavesXLRLLRR)

private theorem leavesXLRRLL : acceptedLeaves test 27 boxXLRRLL = some 14 := by
  have h : accept test boxXLRRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRRLL false = boxXLRRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRRLL true = boxXLRRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRLLL)
    (by rw [hr]; exact leavesXLRRLLR)

private theorem leavesXLRRLR : acceptedLeaves test 27 boxXLRRLR = some 14 := by
  have h : accept test boxXLRRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRRLR false = boxXLRRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRRLR true = boxXLRRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRLRL)
    (by rw [hr]; exact leavesXLRRLRR)

private theorem leavesXLRLL : acceptedLeaves test 28 boxXLRLL = some 28 := by
  have h : accept test boxXLRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRLL false = boxXLRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRLL true = boxXLRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRLLL)
    (by rw [hr]; exact leavesXLRLLR)

private theorem leavesXLRLR : acceptedLeaves test 28 boxXLRLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRRL : acceptedLeaves test 28 boxXLRRL = some 28 := by
  have h : accept test boxXLRRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLRRL false = boxXLRRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLRRL true = boxXLRRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLRRLL)
    (by rw [hr]; exact leavesXLRRLR)

private theorem leavesXLRRR : acceptedLeaves test 28 boxXLRRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLRL : acceptedLeaves test 29 boxXLRL = some 32 := by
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

private theorem leavesXLRR : acceptedLeaves test 29 boxXLRR = some 32 := by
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

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 64 := by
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
    acceptedLeaves .innerCurvature 30 ![⟨(-140737488356), 140737488356⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩] = some 64 :=
  leavesXLR

end Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayLeftRight
