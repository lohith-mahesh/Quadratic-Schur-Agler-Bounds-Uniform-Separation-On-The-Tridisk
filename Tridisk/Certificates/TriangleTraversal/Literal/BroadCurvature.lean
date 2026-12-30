import Tridisk.Certificates.TriangleTraversal.LiteralCheck
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureLeftLeftLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureLeftLeftLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureLeftLeftRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureLeftLeftRightRight
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureRightLeftLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureRightLeftLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureRightLeftRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvatureRightLeftRightRight

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplay
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxX : Box 3 := ![⟨(-422212465066), 211106232533⟩, ⟨0, 1231453023110⟩, ⟨0, 0⟩]
private def boxXL : Box 3 := ![⟨(-422212465066), 211106232533⟩, ⟨0, 615726511555⟩, ⟨0, 0⟩]
private def boxXLL : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨0, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLL : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLR : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLR : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨0, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRL : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLRR : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXR : Box 3 := ![⟨(-422212465066), 211106232533⟩, ⟨615726511555, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRL : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨615726511555, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLL : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLR : Box 3 := ![⟨(-422212465066), (-105553116267)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRR : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨615726511555, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRL : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRRR : Box 3 := ![⟨(-105553116267), 211106232533⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 204 := by
  exact BroadCurvatureReplayLeftLeftLeftLeft.count

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 10 := by
  exact BroadCurvatureReplayLeftLeftLeftRight.count

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 183 := by
  exact BroadCurvatureReplayLeftLeftRightLeft.count

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 10 := by
  exact BroadCurvatureReplayLeftLeftRightRight.count

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 163 := by
  exact BroadCurvatureReplayRightLeftLeftLeft.count

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 10 := by
  exact BroadCurvatureReplayRightLeftLeftRight.count

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 148 := by
  exact BroadCurvatureReplayRightLeftRightLeft.count

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 10 := by
  exact BroadCurvatureReplayRightLeftRightRight.count

private theorem leavesXLLL : acceptedLeaves test 29 boxXLLL = some 214 := by
  join_triangle_counts leavesXLLLL, leavesXLLLR

private theorem leavesXLLR : acceptedLeaves test 29 boxXLLR = some 193 := by
  join_triangle_counts leavesXLLRL, leavesXLLRR

private theorem leavesXLRL : acceptedLeaves test 29 boxXLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLRR : acceptedLeaves test 29 boxXLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLL : acceptedLeaves test 29 boxXRLL = some 173 := by
  join_triangle_counts leavesXRLLL, leavesXRLLR

private theorem leavesXRLR : acceptedLeaves test 29 boxXRLR = some 158 := by
  join_triangle_counts leavesXRLRL, leavesXRLRR

private theorem leavesXRRL : acceptedLeaves test 29 boxXRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRRR : acceptedLeaves test 29 boxXRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 407 := by
  join_triangle_counts leavesXLLL, leavesXLLR

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 10 := by
  join_triangle_counts leavesXLRL, leavesXLRR

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 331 := by
  join_triangle_counts leavesXRLL, leavesXRLR

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 10 := by
  join_triangle_counts leavesXRRL, leavesXRRR

private theorem leavesXL : acceptedLeaves test 31 boxXL = some 417 := by
  join_triangle_counts leavesXLL, leavesXLR

private theorem leavesXR : acceptedLeaves test 31 boxXR = some 341 := by
  join_triangle_counts leavesXRL, leavesXRR

private theorem leavesX : acceptedLeaves test 32 boxX = some 758 := by
  join_triangle_counts leavesXL, leavesXR

theorem count : check .broadCurvature = some 758 := by
  have h : initialBox test = boxX := by
    funext j
    fin_cases j <;> rfl
  change acceptedLeaves test 32 (initialBox test) = _
  rw [h]
  exact leavesX

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplay
