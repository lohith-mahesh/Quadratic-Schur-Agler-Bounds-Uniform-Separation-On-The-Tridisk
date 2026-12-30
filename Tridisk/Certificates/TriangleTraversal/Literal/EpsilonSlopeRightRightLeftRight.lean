import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightLeftRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRLR : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLRL : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1019797034762⟩, ⟨0, 0⟩]
private def boxXRRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1010176308019⟩, ⟨0, 0⟩]
private def boxXRRLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1005365944647⟩, ⟨0, 0⟩]
private def boxXRRLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨1005365944647, 1010176308019⟩, ⟨0, 0⟩]
private def boxXRRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨1010176308019, 1019797034762⟩, ⟨0, 0⟩]
private def boxXRRLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨1010176308019, 1014986671390⟩, ⟨0, 0⟩]
private def boxXRRLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨1014986671390, 1019797034762⟩, ⟨0, 0⟩]
private def boxXRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨1019797034762, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨1019797034762, 1029417761505⟩, ⟨0, 0⟩]
private def boxXRRLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨1019797034762, 1024607398133⟩, ⟨0, 0⟩]
private def boxXRRLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨1024607398133, 1029417761505⟩, ⟨0, 0⟩]
private def boxXRRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨1029417761505, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRRLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨1029417761505, 1034228124876⟩, ⟨0, 0⟩]
private def boxXRRLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨1034228124876, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRRLRR : Box 3 := ![⟨0, 0⟩, ⟨1039038488248, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨1039038488248, 1058279941734⟩, ⟨0, 0⟩]
private def boxXRRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨1039038488248, 1048659214991⟩, ⟨0, 0⟩]
private def boxXRRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨1048659214991, 1058279941734⟩, ⟨0, 0⟩]
private def boxXRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨1058279941734, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨1058279941734, 1067900668477⟩, ⟨0, 0⟩]
private def boxXRRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨1067900668477, 1077521395221⟩, ⟨0, 0⟩]

private theorem leavesXRRLRLLLL : acceptedLeaves test 24 boxXRRLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLLLR : acceptedLeaves test 24 boxXRRLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLLRL : acceptedLeaves test 24 boxXRRLRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLLRR : acceptedLeaves test 24 boxXRRLRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLRLL : acceptedLeaves test 24 boxXRRLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLRLR : acceptedLeaves test 24 boxXRRLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLRRL : acceptedLeaves test 24 boxXRRLRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLRRR : acceptedLeaves test 24 boxXRRLRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLLL : acceptedLeaves test 25 boxXRRLRLLL = some 16 := by
  join_triangle_counts leavesXRRLRLLLL, leavesXRRLRLLLR

private theorem leavesXRRLRLLR : acceptedLeaves test 25 boxXRRLRLLR = some 16 := by
  join_triangle_counts leavesXRRLRLLRL, leavesXRRLRLLRR

private theorem leavesXRRLRLRL : acceptedLeaves test 25 boxXRRLRLRL = some 16 := by
  join_triangle_counts leavesXRRLRLRLL, leavesXRRLRLRLR

private theorem leavesXRRLRLRR : acceptedLeaves test 25 boxXRRLRLRR = some 16 := by
  join_triangle_counts leavesXRRLRLRRL, leavesXRRLRLRRR

private theorem leavesXRRLRRLL : acceptedLeaves test 25 boxXRRLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRRLR : acceptedLeaves test 25 boxXRRLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRRRL : acceptedLeaves test 25 boxXRRLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRRRR : acceptedLeaves test 25 boxXRRLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLRLL : acceptedLeaves test 26 boxXRRLRLL = some 32 := by
  join_triangle_counts leavesXRRLRLLL, leavesXRRLRLLR

private theorem leavesXRRLRLR : acceptedLeaves test 26 boxXRRLRLR = some 32 := by
  join_triangle_counts leavesXRRLRLRL, leavesXRRLRLRR

private theorem leavesXRRLRRL : acceptedLeaves test 26 boxXRRLRRL = some 16 := by
  join_triangle_counts leavesXRRLRRLL, leavesXRRLRRLR

private theorem leavesXRRLRRR : acceptedLeaves test 26 boxXRRLRRR = some 16 := by
  join_triangle_counts leavesXRRLRRRL, leavesXRRLRRRR

private theorem leavesXRRLRL : acceptedLeaves test 27 boxXRRLRL = some 64 := by
  join_triangle_counts leavesXRRLRLL, leavesXRRLRLR

private theorem leavesXRRLRR : acceptedLeaves test 27 boxXRRLRR = some 32 := by
  join_triangle_counts leavesXRRLRRL, leavesXRRLRRR

private theorem leavesXRRLR : acceptedLeaves test 28 boxXRRLR = some 96 := by
  join_triangle_counts leavesXRRLRL, leavesXRRLRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩] = some 96 :=
  leavesXRRLR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightLeftRight
