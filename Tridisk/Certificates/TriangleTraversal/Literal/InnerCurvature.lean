import Tridisk.Certificates.TriangleTraversal.Join
import Tridisk.Certificates.TriangleTraversal.Literal.InnerCurvatureLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.InnerCurvatureLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.InnerCurvatureRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.InnerCurvatureRightRight

namespace Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplay
private def test : Test := .innerCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxX : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨0, 1231453023110⟩, ⟨0, 0⟩]
private def boxXL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨0, 615726511555⟩, ⟨0, 0⟩]
private def boxXLL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨615726511555, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRL : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRR : Box 3 := ![⟨(-140737488356), 140737488356⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 64 := by
  exact InnerCurvatureReplayLeftLeft.count

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 64 := by
  exact InnerCurvatureReplayLeftRight.count

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 64 := by
  exact InnerCurvatureReplayRightLeft.count

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 59 := by
  exact InnerCurvatureReplayRightRight.count

private theorem leavesXL : acceptedLeaves test 31 boxXL = some 128 := by
  have h : accept test boxXL = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXL false = boxXLL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXL true = boxXLR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXLL)
    (by rw [hr]; exact leavesXLR)

private theorem leavesXR : acceptedLeaves test 31 boxXR = some 123 := by
  have h : accept test boxXR = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxXR false = boxXRL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxXR true = boxXRR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXRL)
    (by rw [hr]; exact leavesXRR)

private theorem leavesX : acceptedLeaves test 32 boxX = some 251 := by
  have h : accept test boxX = false := by
    rw [← fastAccept_eq]
    decide +kernel
  have hl : child boxX false = boxXL := by
    funext j
    fin_cases j <;> rfl
  have hr : child boxX true = boxXR := by
    funext j
    fin_cases j <;> rfl
  exact acceptedLeaves_join h (by rw [hl]; exact leavesXL)
    (by rw [hr]; exact leavesXR)

theorem count : check .innerCurvature = some 251 := by
  have h : initialBox test = boxX := by
    funext j
    fin_cases j <;> rfl
  change acceptedLeaves test 32 (initialBox test) = _
  rw [h]
  exact leavesX

end Tridisk.Certificates.TriangleDerivativeChecks.InnerCurvatureReplay
