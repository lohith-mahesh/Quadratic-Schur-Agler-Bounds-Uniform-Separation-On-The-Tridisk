import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftLeftRight
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLLR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLRL : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLRR : Box 3 := ![⟨(-263882790667), (-105553116267)⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]

private theorem leavesXLLLRL : acceptedLeaves test 27 boxXLLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLRR : acceptedLeaves test 27 boxXLLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 10 := by
  join_triangle_counts leavesXLLLRL, leavesXLLLRR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-263882790667), (-105553116267)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩] = some 10 :=
  leavesXLLLR

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftLeftRight
