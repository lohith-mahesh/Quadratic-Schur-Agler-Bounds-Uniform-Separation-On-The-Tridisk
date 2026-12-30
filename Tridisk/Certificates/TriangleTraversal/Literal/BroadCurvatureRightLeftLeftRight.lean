import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftLeftRight
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLLR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLRL : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]

private theorem leavesXRLLRL : acceptedLeaves test 27 boxXRLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLRR : acceptedLeaves test 27 boxXRLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 10 := by
  join_triangle_counts leavesXRLLRL, leavesXRLLRR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-263882790667), (-105553116267)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩] = some 10 :=
  leavesXRLLR

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftLeftRight
