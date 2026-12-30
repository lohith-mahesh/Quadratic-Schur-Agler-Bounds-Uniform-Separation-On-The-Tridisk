import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightLeftRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLRLR : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLRL : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 423311976693⟩, ⟨0, 0⟩]
private def boxXLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 404070523207⟩, ⟨0, 0⟩]
private def boxXLRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 394449796464⟩, ⟨0, 0⟩]
private def boxXLRLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 389639433092⟩, ⟨0, 0⟩]
private def boxXLRLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨389639433092, 394449796464⟩, ⟨0, 0⟩]
private def boxXLRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨394449796464, 404070523207⟩, ⟨0, 0⟩]
private def boxXLRLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨394449796464, 399260159835⟩, ⟨0, 0⟩]
private def boxXLRLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨399260159835, 404070523207⟩, ⟨0, 0⟩]
private def boxXLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨404070523207, 423311976693⟩, ⟨0, 0⟩]
private def boxXLRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨404070523207, 413691249950⟩, ⟨0, 0⟩]
private def boxXLRLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨404070523207, 408880886578⟩, ⟨0, 0⟩]
private def boxXLRLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨408880886578, 413691249950⟩, ⟨0, 0⟩]
private def boxXLRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨413691249950, 423311976693⟩, ⟨0, 0⟩]
private def boxXLRLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨413691249950, 418501613321⟩, ⟨0, 0⟩]
private def boxXLRLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨418501613321, 423311976693⟩, ⟨0, 0⟩]
private def boxXLRLRR : Box 3 := ![⟨0, 0⟩, ⟨423311976693, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨423311976693, 442553430179⟩, ⟨0, 0⟩]
private def boxXLRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨423311976693, 432932703436⟩, ⟨0, 0⟩]
private def boxXLRLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨423311976693, 428122340064⟩, ⟨0, 0⟩]
private def boxXLRLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨428122340064, 432932703436⟩, ⟨0, 0⟩]
private def boxXLRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨432932703436, 442553430179⟩, ⟨0, 0⟩]
private def boxXLRLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨432932703436, 437743066807⟩, ⟨0, 0⟩]
private def boxXLRLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨437743066807, 442553430179⟩, ⟨0, 0⟩]
private def boxXLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨442553430179, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨442553430179, 452174156922⟩, ⟨0, 0⟩]
private def boxXLRLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨442553430179, 447363793550⟩, ⟨0, 0⟩]
private def boxXLRLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨447363793550, 452174156922⟩, ⟨0, 0⟩]
private def boxXLRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨452174156922, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨452174156922, 456984520294⟩, ⟨0, 0⟩]
private def boxXLRLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨456984520294, 461794883666⟩, ⟨0, 0⟩]

private theorem leavesXLRLRLLLL : acceptedLeaves test 24 boxXLRLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLLLR : acceptedLeaves test 24 boxXLRLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLLRL : acceptedLeaves test 24 boxXLRLRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLLRR : acceptedLeaves test 24 boxXLRLRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLRLL : acceptedLeaves test 24 boxXLRLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLRLR : acceptedLeaves test 24 boxXLRLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLRRL : acceptedLeaves test 24 boxXLRLRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLRRR : acceptedLeaves test 24 boxXLRLRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRLLL : acceptedLeaves test 24 boxXLRLRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRLLR : acceptedLeaves test 24 boxXLRLRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRLRL : acceptedLeaves test 24 boxXLRLRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRLRR : acceptedLeaves test 24 boxXLRLRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRRLL : acceptedLeaves test 24 boxXLRLRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRRLR : acceptedLeaves test 24 boxXLRLRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRRRL : acceptedLeaves test 24 boxXLRLRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRRRRR : acceptedLeaves test 24 boxXLRLRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLRLLL : acceptedLeaves test 25 boxXLRLRLLL = some 16 := by
  join_triangle_counts leavesXLRLRLLLL, leavesXLRLRLLLR

private theorem leavesXLRLRLLR : acceptedLeaves test 25 boxXLRLRLLR = some 16 := by
  join_triangle_counts leavesXLRLRLLRL, leavesXLRLRLLRR

private theorem leavesXLRLRLRL : acceptedLeaves test 25 boxXLRLRLRL = some 16 := by
  join_triangle_counts leavesXLRLRLRLL, leavesXLRLRLRLR

private theorem leavesXLRLRLRR : acceptedLeaves test 25 boxXLRLRLRR = some 16 := by
  join_triangle_counts leavesXLRLRLRRL, leavesXLRLRLRRR

private theorem leavesXLRLRRLL : acceptedLeaves test 25 boxXLRLRRLL = some 16 := by
  join_triangle_counts leavesXLRLRRLLL, leavesXLRLRRLLR

private theorem leavesXLRLRRLR : acceptedLeaves test 25 boxXLRLRRLR = some 16 := by
  join_triangle_counts leavesXLRLRRLRL, leavesXLRLRRLRR

private theorem leavesXLRLRRRL : acceptedLeaves test 25 boxXLRLRRRL = some 16 := by
  join_triangle_counts leavesXLRLRRRLL, leavesXLRLRRRLR

private theorem leavesXLRLRRRR : acceptedLeaves test 25 boxXLRLRRRR = some 16 := by
  join_triangle_counts leavesXLRLRRRRL, leavesXLRLRRRRR

private theorem leavesXLRLRLL : acceptedLeaves test 26 boxXLRLRLL = some 32 := by
  join_triangle_counts leavesXLRLRLLL, leavesXLRLRLLR

private theorem leavesXLRLRLR : acceptedLeaves test 26 boxXLRLRLR = some 32 := by
  join_triangle_counts leavesXLRLRLRL, leavesXLRLRLRR

private theorem leavesXLRLRRL : acceptedLeaves test 26 boxXLRLRRL = some 32 := by
  join_triangle_counts leavesXLRLRRLL, leavesXLRLRRLR

private theorem leavesXLRLRRR : acceptedLeaves test 26 boxXLRLRRR = some 32 := by
  join_triangle_counts leavesXLRLRRRL, leavesXLRLRRRR

private theorem leavesXLRLRL : acceptedLeaves test 27 boxXLRLRL = some 64 := by
  join_triangle_counts leavesXLRLRLL, leavesXLRLRLR

private theorem leavesXLRLRR : acceptedLeaves test 27 boxXLRLRR = some 64 := by
  join_triangle_counts leavesXLRLRRL, leavesXLRLRRR

private theorem leavesXLRLR : acceptedLeaves test 28 boxXLRLR = some 128 := by
  join_triangle_counts leavesXLRLRL, leavesXLRLRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLRLR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightLeftRight
