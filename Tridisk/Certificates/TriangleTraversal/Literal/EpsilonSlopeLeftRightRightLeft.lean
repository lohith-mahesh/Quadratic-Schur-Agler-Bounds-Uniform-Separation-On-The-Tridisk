import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightRightLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLRRL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 500277790638⟩, ⟨0, 0⟩]
private def boxXLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 481036337152⟩, ⟨0, 0⟩]
private def boxXLRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 471415610409⟩, ⟨0, 0⟩]
private def boxXLRRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 466605247037⟩, ⟨0, 0⟩]
private def boxXLRRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨466605247037, 471415610409⟩, ⟨0, 0⟩]
private def boxXLRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨471415610409, 481036337152⟩, ⟨0, 0⟩]
private def boxXLRRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨471415610409, 476225973780⟩, ⟨0, 0⟩]
private def boxXLRRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨476225973780, 481036337152⟩, ⟨0, 0⟩]
private def boxXLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨481036337152, 500277790638⟩, ⟨0, 0⟩]
private def boxXLRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨481036337152, 490657063895⟩, ⟨0, 0⟩]
private def boxXLRRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨481036337152, 485846700523⟩, ⟨0, 0⟩]
private def boxXLRRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨485846700523, 490657063895⟩, ⟨0, 0⟩]
private def boxXLRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨490657063895, 500277790638⟩, ⟨0, 0⟩]
private def boxXLRRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨490657063895, 495467427266⟩, ⟨0, 0⟩]
private def boxXLRRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨495467427266, 500277790638⟩, ⟨0, 0⟩]
private def boxXLRRLR : Box 3 := ![⟨0, 0⟩, ⟨500277790638, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨500277790638, 519519244124⟩, ⟨0, 0⟩]
private def boxXLRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨500277790638, 509898517381⟩, ⟨0, 0⟩]
private def boxXLRRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨500277790638, 505088154009⟩, ⟨0, 0⟩]
private def boxXLRRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨505088154009, 509898517381⟩, ⟨0, 0⟩]
private def boxXLRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨509898517381, 519519244124⟩, ⟨0, 0⟩]
private def boxXLRRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨509898517381, 514708880752⟩, ⟨0, 0⟩]
private def boxXLRRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨514708880752, 519519244124⟩, ⟨0, 0⟩]
private def boxXLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨519519244124, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨519519244124, 529139970867⟩, ⟨0, 0⟩]
private def boxXLRRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨519519244124, 524329607495⟩, ⟨0, 0⟩]
private def boxXLRRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨524329607495, 529139970867⟩, ⟨0, 0⟩]
private def boxXLRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨529139970867, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨529139970867, 533950334238⟩, ⟨0, 0⟩]
private def boxXLRRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨533950334238, 538760697610⟩, ⟨0, 0⟩]

private theorem leavesXLRRLLLLL : acceptedLeaves test 24 boxXLRRLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLLLR : acceptedLeaves test 24 boxXLRRLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLLRL : acceptedLeaves test 24 boxXLRRLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLLRR : acceptedLeaves test 24 boxXLRRLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLRLL : acceptedLeaves test 24 boxXLRRLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLRLR : acceptedLeaves test 24 boxXLRRLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLRRL : acceptedLeaves test 24 boxXLRRLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLRRR : acceptedLeaves test 24 boxXLRRLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRLLL : acceptedLeaves test 24 boxXLRRLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRLLR : acceptedLeaves test 24 boxXLRRLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRLRL : acceptedLeaves test 24 boxXLRRLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRLRR : acceptedLeaves test 24 boxXLRRLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRRLL : acceptedLeaves test 24 boxXLRRLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRRLR : acceptedLeaves test 24 boxXLRRLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRRRL : acceptedLeaves test 24 boxXLRRLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLRRRR : acceptedLeaves test 24 boxXLRRLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRLLLL : acceptedLeaves test 25 boxXLRRLLLL = some 16 := by
  join_triangle_counts leavesXLRRLLLLL, leavesXLRRLLLLR

private theorem leavesXLRRLLLR : acceptedLeaves test 25 boxXLRRLLLR = some 16 := by
  join_triangle_counts leavesXLRRLLLRL, leavesXLRRLLLRR

private theorem leavesXLRRLLRL : acceptedLeaves test 25 boxXLRRLLRL = some 16 := by
  join_triangle_counts leavesXLRRLLRLL, leavesXLRRLLRLR

private theorem leavesXLRRLLRR : acceptedLeaves test 25 boxXLRRLLRR = some 16 := by
  join_triangle_counts leavesXLRRLLRRL, leavesXLRRLLRRR

private theorem leavesXLRRLRLL : acceptedLeaves test 25 boxXLRRLRLL = some 16 := by
  join_triangle_counts leavesXLRRLRLLL, leavesXLRRLRLLR

private theorem leavesXLRRLRLR : acceptedLeaves test 25 boxXLRRLRLR = some 16 := by
  join_triangle_counts leavesXLRRLRLRL, leavesXLRRLRLRR

private theorem leavesXLRRLRRL : acceptedLeaves test 25 boxXLRRLRRL = some 16 := by
  join_triangle_counts leavesXLRRLRRLL, leavesXLRRLRRLR

private theorem leavesXLRRLRRR : acceptedLeaves test 25 boxXLRRLRRR = some 16 := by
  join_triangle_counts leavesXLRRLRRRL, leavesXLRRLRRRR

private theorem leavesXLRRLLL : acceptedLeaves test 26 boxXLRRLLL = some 32 := by
  join_triangle_counts leavesXLRRLLLL, leavesXLRRLLLR

private theorem leavesXLRRLLR : acceptedLeaves test 26 boxXLRRLLR = some 32 := by
  join_triangle_counts leavesXLRRLLRL, leavesXLRRLLRR

private theorem leavesXLRRLRL : acceptedLeaves test 26 boxXLRRLRL = some 32 := by
  join_triangle_counts leavesXLRRLRLL, leavesXLRRLRLR

private theorem leavesXLRRLRR : acceptedLeaves test 26 boxXLRRLRR = some 32 := by
  join_triangle_counts leavesXLRRLRRL, leavesXLRRLRRR

private theorem leavesXLRRLL : acceptedLeaves test 27 boxXLRRLL = some 64 := by
  join_triangle_counts leavesXLRRLLL, leavesXLRRLLR

private theorem leavesXLRRLR : acceptedLeaves test 27 boxXLRRLR = some 64 := by
  join_triangle_counts leavesXLRRLRL, leavesXLRRLRR

private theorem leavesXLRRL : acceptedLeaves test 28 boxXLRRL = some 128 := by
  join_triangle_counts leavesXLRRLL, leavesXLRRLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLRRL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightRightLeft
