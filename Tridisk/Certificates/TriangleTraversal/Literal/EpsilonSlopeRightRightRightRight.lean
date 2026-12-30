import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightRightRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRRR : Box 3 := ![⟨0, 0⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRRL : Box 3 := ![⟨0, 0⟩, ⟨1154487209165, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨1154487209165, 1173728662651⟩, ⟨0, 0⟩]
private def boxXRRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨1154487209165, 1164107935908⟩, ⟨0, 0⟩]
private def boxXRRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨1164107935908, 1173728662651⟩, ⟨0, 0⟩]
private def boxXRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨1173728662651, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨1173728662651, 1183349389394⟩, ⟨0, 0⟩]
private def boxXRRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨1183349389394, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRRRRR : Box 3 := ![⟨0, 0⟩, ⟨1192970116137, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨1192970116137, 1212211569623⟩, ⟨0, 0⟩]
private def boxXRRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨1192970116137, 1202590842880⟩, ⟨0, 0⟩]
private def boxXRRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨1202590842880, 1212211569623⟩, ⟨0, 0⟩]
private def boxXRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨1212211569623, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨1212211569623, 1221832296366⟩, ⟨0, 0⟩]
private def boxXRRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨1221832296366, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXRRRRLLL : acceptedLeaves test 25 boxXRRRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRLLR : acceptedLeaves test 25 boxXRRRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRLRL : acceptedLeaves test 25 boxXRRRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRLRR : acceptedLeaves test 25 boxXRRRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRRLL : acceptedLeaves test 25 boxXRRRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRRLR : acceptedLeaves test 25 boxXRRRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRRRL : acceptedLeaves test 25 boxXRRRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRRRR : acceptedLeaves test 25 boxXRRRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRRRLL : acceptedLeaves test 26 boxXRRRRLL = some 16 := by
  join_triangle_counts leavesXRRRRLLL, leavesXRRRRLLR

private theorem leavesXRRRRLR : acceptedLeaves test 26 boxXRRRRLR = some 16 := by
  join_triangle_counts leavesXRRRRLRL, leavesXRRRRLRR

private theorem leavesXRRRRRL : acceptedLeaves test 26 boxXRRRRRL = some 16 := by
  join_triangle_counts leavesXRRRRRLL, leavesXRRRRRLR

private theorem leavesXRRRRRR : acceptedLeaves test 26 boxXRRRRRR = some 16 := by
  join_triangle_counts leavesXRRRRRRL, leavesXRRRRRRR

private theorem leavesXRRRRL : acceptedLeaves test 27 boxXRRRRL = some 32 := by
  join_triangle_counts leavesXRRRRLL, leavesXRRRRLR

private theorem leavesXRRRRR : acceptedLeaves test 27 boxXRRRRR = some 32 := by
  join_triangle_counts leavesXRRRRRL, leavesXRRRRRR

private theorem leavesXRRRR : acceptedLeaves test 28 boxXRRRR = some 64 := by
  join_triangle_counts leavesXRRRRL, leavesXRRRRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩] = some 64 :=
  leavesXRRRR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightRightRight
