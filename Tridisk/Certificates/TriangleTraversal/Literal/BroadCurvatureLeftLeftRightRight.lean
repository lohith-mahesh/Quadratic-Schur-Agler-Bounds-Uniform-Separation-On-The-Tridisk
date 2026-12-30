import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftRightRight
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRRL : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]

private theorem leavesXLLRRL : acceptedLeaves test 27 boxXLLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRRR : acceptedLeaves test 27 boxXLLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 10 := by
  join_triangle_counts leavesXLLRRL, leavesXLLRRR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-263882790667), (-105553116267)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩] = some 10 :=
  leavesXLLRR

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftRightRight
