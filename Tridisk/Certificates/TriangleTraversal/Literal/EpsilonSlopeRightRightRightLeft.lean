import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightRightLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRRL : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLL : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1096762848707⟩, ⟨0, 0⟩]
private def boxXRRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1087142121964⟩, ⟨0, 0⟩]
private def boxXRRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨1087142121964, 1096762848707⟩, ⟨0, 0⟩]
private def boxXRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨1096762848707, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨1096762848707, 1106383575450⟩, ⟨0, 0⟩]
private def boxXRRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨1106383575450, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRRRLR : Box 3 := ![⟨0, 0⟩, ⟨1116004302193, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨1116004302193, 1135245755679⟩, ⟨0, 0⟩]
private def boxXRRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨1116004302193, 1125625028936⟩, ⟨0, 0⟩]
private def boxXRRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨1125625028936, 1135245755679⟩, ⟨0, 0⟩]
private def boxXRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨1135245755679, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨1135245755679, 1144866482422⟩, ⟨0, 0⟩]
private def boxXRRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨1144866482422, 1154487209165⟩, ⟨0, 0⟩]

private theorem leavesXRRRLLLL : acceptedLeaves test 25 boxXRRRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLLLR : acceptedLeaves test 25 boxXRRRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLLRL : acceptedLeaves test 25 boxXRRRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLLRR : acceptedLeaves test 25 boxXRRRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLRLL : acceptedLeaves test 25 boxXRRRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLRLR : acceptedLeaves test 25 boxXRRRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLRRL : acceptedLeaves test 25 boxXRRRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLRRR : acceptedLeaves test 25 boxXRRRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRLLL : acceptedLeaves test 26 boxXRRRLLL = some 16 := by
  join_triangle_counts leavesXRRRLLLL, leavesXRRRLLLR

private theorem leavesXRRRLLR : acceptedLeaves test 26 boxXRRRLLR = some 16 := by
  join_triangle_counts leavesXRRRLLRL, leavesXRRRLLRR

private theorem leavesXRRRLRL : acceptedLeaves test 26 boxXRRRLRL = some 16 := by
  join_triangle_counts leavesXRRRLRLL, leavesXRRRLRLR

private theorem leavesXRRRLRR : acceptedLeaves test 26 boxXRRRLRR = some 16 := by
  join_triangle_counts leavesXRRRLRRL, leavesXRRRLRRR

private theorem leavesXRRRLL : acceptedLeaves test 27 boxXRRRLL = some 32 := by
  join_triangle_counts leavesXRRRLLL, leavesXRRRLLR

private theorem leavesXRRRLR : acceptedLeaves test 27 boxXRRRLR = some 32 := by
  join_triangle_counts leavesXRRRLRL, leavesXRRRLRR

private theorem leavesXRRRL : acceptedLeaves test 28 boxXRRRL = some 64 := by
  join_triangle_counts leavesXRRRLL, leavesXRRRLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩] = some 64 :=
  leavesXRRRL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightRightLeft
