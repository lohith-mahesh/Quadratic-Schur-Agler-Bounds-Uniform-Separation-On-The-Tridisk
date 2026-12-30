import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftRightRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLRR : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRRL : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 865865406873⟩, ⟨0, 0⟩]
private def boxXRLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 856244680130⟩, ⟨0, 0⟩]
private def boxXRLRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 851434316758⟩, ⟨0, 0⟩]
private def boxXRLRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨851434316758, 856244680130⟩, ⟨0, 0⟩]
private def boxXRLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨856244680130, 865865406873⟩, ⟨0, 0⟩]
private def boxXRLRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨856244680130, 861055043501⟩, ⟨0, 0⟩]
private def boxXRLRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨861055043501, 865865406873⟩, ⟨0, 0⟩]
private def boxXRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨865865406873, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨865865406873, 875486133616⟩, ⟨0, 0⟩]
private def boxXRLRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨865865406873, 870675770244⟩, ⟨0, 0⟩]
private def boxXRLRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨870675770244, 875486133616⟩, ⟨0, 0⟩]
private def boxXRLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨875486133616, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨875486133616, 880296496987⟩, ⟨0, 0⟩]
private def boxXRLRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨880296496987, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLRRR : Box 3 := ![⟨0, 0⟩, ⟨885106860359, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨885106860359, 904348313845⟩, ⟨0, 0⟩]
private def boxXRLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨885106860359, 894727587102⟩, ⟨0, 0⟩]
private def boxXRLRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨885106860359, 889917223730⟩, ⟨0, 0⟩]
private def boxXRLRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨889917223730, 894727587102⟩, ⟨0, 0⟩]
private def boxXRLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨894727587102, 904348313845⟩, ⟨0, 0⟩]
private def boxXRLRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨894727587102, 899537950473⟩, ⟨0, 0⟩]
private def boxXRLRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨899537950473, 904348313845⟩, ⟨0, 0⟩]
private def boxXRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨904348313845, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨904348313845, 913969040588⟩, ⟨0, 0⟩]
private def boxXRLRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨904348313845, 909158677216⟩, ⟨0, 0⟩]
private def boxXRLRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨909158677216, 913969040588⟩, ⟨0, 0⟩]
private def boxXRLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨913969040588, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨913969040588, 918779403960⟩, ⟨0, 0⟩]
private def boxXRLRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨918779403960, 923589767332⟩, ⟨0, 0⟩]

private theorem leavesXRLRRLLLL : acceptedLeaves test 24 boxXRLRRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLLLR : acceptedLeaves test 24 boxXRLRRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLLRL : acceptedLeaves test 24 boxXRLRRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLLRR : acceptedLeaves test 24 boxXRLRRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLRLL : acceptedLeaves test 24 boxXRLRRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLRLR : acceptedLeaves test 24 boxXRLRRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLRRL : acceptedLeaves test 24 boxXRLRRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLRRR : acceptedLeaves test 24 boxXRLRRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRLLL : acceptedLeaves test 24 boxXRLRRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRLLR : acceptedLeaves test 24 boxXRLRRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRLRL : acceptedLeaves test 24 boxXRLRRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRLRR : acceptedLeaves test 24 boxXRLRRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRRLL : acceptedLeaves test 24 boxXRLRRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRRLR : acceptedLeaves test 24 boxXRLRRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRRRL : acceptedLeaves test 24 boxXRLRRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRRRRR : acceptedLeaves test 24 boxXRLRRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRRLLL : acceptedLeaves test 25 boxXRLRRLLL = some 16 := by
  join_triangle_counts leavesXRLRRLLLL, leavesXRLRRLLLR

private theorem leavesXRLRRLLR : acceptedLeaves test 25 boxXRLRRLLR = some 16 := by
  join_triangle_counts leavesXRLRRLLRL, leavesXRLRRLLRR

private theorem leavesXRLRRLRL : acceptedLeaves test 25 boxXRLRRLRL = some 16 := by
  join_triangle_counts leavesXRLRRLRLL, leavesXRLRRLRLR

private theorem leavesXRLRRLRR : acceptedLeaves test 25 boxXRLRRLRR = some 16 := by
  join_triangle_counts leavesXRLRRLRRL, leavesXRLRRLRRR

private theorem leavesXRLRRRLL : acceptedLeaves test 25 boxXRLRRRLL = some 16 := by
  join_triangle_counts leavesXRLRRRLLL, leavesXRLRRRLLR

private theorem leavesXRLRRRLR : acceptedLeaves test 25 boxXRLRRRLR = some 16 := by
  join_triangle_counts leavesXRLRRRLRL, leavesXRLRRRLRR

private theorem leavesXRLRRRRL : acceptedLeaves test 25 boxXRLRRRRL = some 16 := by
  join_triangle_counts leavesXRLRRRRLL, leavesXRLRRRRLR

private theorem leavesXRLRRRRR : acceptedLeaves test 25 boxXRLRRRRR = some 16 := by
  join_triangle_counts leavesXRLRRRRRL, leavesXRLRRRRRR

private theorem leavesXRLRRLL : acceptedLeaves test 26 boxXRLRRLL = some 32 := by
  join_triangle_counts leavesXRLRRLLL, leavesXRLRRLLR

private theorem leavesXRLRRLR : acceptedLeaves test 26 boxXRLRRLR = some 32 := by
  join_triangle_counts leavesXRLRRLRL, leavesXRLRRLRR

private theorem leavesXRLRRRL : acceptedLeaves test 26 boxXRLRRRL = some 32 := by
  join_triangle_counts leavesXRLRRRLL, leavesXRLRRRLR

private theorem leavesXRLRRRR : acceptedLeaves test 26 boxXRLRRRR = some 32 := by
  join_triangle_counts leavesXRLRRRRL, leavesXRLRRRRR

private theorem leavesXRLRRL : acceptedLeaves test 27 boxXRLRRL = some 64 := by
  join_triangle_counts leavesXRLRRLL, leavesXRLRRLR

private theorem leavesXRLRRR : acceptedLeaves test 27 boxXRLRRR = some 64 := by
  join_triangle_counts leavesXRLRRRL, leavesXRLRRRR

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 128 := by
  join_triangle_counts leavesXRLRRL, leavesXRLRRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩] = some 128 :=
  leavesXRLRR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftRightRight
