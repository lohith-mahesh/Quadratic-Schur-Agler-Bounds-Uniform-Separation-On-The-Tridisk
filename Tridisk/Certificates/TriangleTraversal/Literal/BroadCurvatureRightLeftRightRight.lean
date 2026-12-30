import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftRightRight
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRRL : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXRLRRL : acceptedLeaves test 27 boxXRLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRRR : acceptedLeaves test 27 boxXRLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 10 := by
  join_triangle_counts leavesXRLRRL, leavesXRLRRR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-263882790667), (-105553116267)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩] = some 10 :=
  leavesXRLRR

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftRightRight
