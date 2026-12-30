import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayLeftLeft
private def test : Test := .innerCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨0, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨38482906972, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨76965813944, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨115448720916, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLR : Box 3 := ![⟨0, 140737488356⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRLL : Box 3 := ![⟨(-140737488356), 0⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLLLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨153931627888, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLRLLLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨192414534860, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLLR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLR : Box 3 := ![⟨(-140737488356), 0⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRLRL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRLRLL : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨230897441832, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLRLRLR : Box 3 := ![⟨(-140737488356), (-70368744178)⟩, ⟨269380348804, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRLRR : Box 3 := ![⟨(-70368744178), 0⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRR : Box 3 := ![⟨0, 140737488356⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]

private theorem leavesXLLLLLLL : acceptedLeaves test 25 boxXLLLLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLLLR : acceptedLeaves test 25 boxXLLLLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLRLL : acceptedLeaves test 25 boxXLLLLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLRLR : acceptedLeaves test 25 boxXLLLLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLLLL : acceptedLeaves test 25 boxXLLRLLLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLLLR : acceptedLeaves test 25 boxXLLRLLLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLRLL : acceptedLeaves test 25 boxXLLRLRLL = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLRLR : acceptedLeaves test 25 boxXLLRLRLR = some 5 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLLL : acceptedLeaves test 26 boxXLLLLLL = some 10 := by
  have h : accept test boxXLLLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLLLLL false = boxXLLLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLLLLL true = boxXLLLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLLLLL)
    (by rw [hr]; exact leavesXLLLLLLR)

private theorem leavesXLLLLLR : acceptedLeaves test 26 boxXLLLLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLRL : acceptedLeaves test 26 boxXLLLLRL = some 10 := by
  have h : accept test boxXLLLLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLLLRL false = boxXLLLLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLLLRL true = boxXLLLLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLLRLL)
    (by rw [hr]; exact leavesXLLLLRLR)

private theorem leavesXLLLLRR : acceptedLeaves test 26 boxXLLLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLLL : acceptedLeaves test 26 boxXLLRLLL = some 10 := by
  have h : accept test boxXLLRLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLRLLL false = boxXLLRLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLRLLL true = boxXLLRLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRLLLL)
    (by rw [hr]; exact leavesXLLRLLLR)

private theorem leavesXLLRLLR : acceptedLeaves test 26 boxXLLRLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRLRL : acceptedLeaves test 26 boxXLLRLRL = some 10 := by
  have h : accept test boxXLLRLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLRLRL false = boxXLLRLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLRLRL true = boxXLLRLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRLRLL)
    (by rw [hr]; exact leavesXLLRLRLR)

private theorem leavesXLLRLRR : acceptedLeaves test 26 boxXLLRLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLLLL : acceptedLeaves test 27 boxXLLLLL = some 14 := by
  have h : accept test boxXLLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLLLL false = boxXLLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLLLL true = boxXLLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLLLL)
    (by rw [hr]; exact leavesXLLLLLR)

private theorem leavesXLLLLR : acceptedLeaves test 27 boxXLLLLR = some 14 := by
  have h : accept test boxXLLLLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLLLR false = boxXLLLLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLLLR true = boxXLLLLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLLRL)
    (by rw [hr]; exact leavesXLLLLRR)

private theorem leavesXLLRLL : acceptedLeaves test 27 boxXLLRLL = some 14 := by
  have h : accept test boxXLLRLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLRLL false = boxXLLRLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLRLL true = boxXLLRLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRLLL)
    (by rw [hr]; exact leavesXLLRLLR)

private theorem leavesXLLRLR : acceptedLeaves test 27 boxXLLRLR = some 14 := by
  have h : accept test boxXLLRLR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLRLR false = boxXLLRLRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLRLR true = boxXLLRLRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRLRL)
    (by rw [hr]; exact leavesXLLRLRR)

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 28 := by
  have h : accept test boxXLLLL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLLL false = boxXLLLLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLLL true = boxXLLLLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLLLL)
    (by rw [hr]; exact leavesXLLLLR)

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 28 := by
  have h : accept test boxXLLRL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXLLRL false = boxXLLRLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXLLRL true = boxXLLRLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLLRLL)
    (by rw [hr]; exact leavesXLLRLR)

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 4 := by
  rw [← fastLeaves_eq]
  decide +kernel

private theorem leavesXLLL : acceptedLeaves test 29 boxXLLL = some 32 := by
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

private theorem leavesXLLR : acceptedLeaves test 29 boxXLLR = some 32 := by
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

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 64 := by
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
    acceptedLeaves .innerCurvature 30 ![⟨(-140737488356), 140737488356⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩] = some 64 :=
  leavesXLL

end Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplayLeftLeft
