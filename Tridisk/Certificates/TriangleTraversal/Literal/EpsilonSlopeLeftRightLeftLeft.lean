import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightLeftLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLRLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 346346162749⟩, ⟨0, 0⟩]
private def boxXLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 327104709263⟩, ⟨0, 0⟩]
private def boxXLRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 317483982520⟩, ⟨0, 0⟩]
private def boxXLRLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 312673619148⟩, ⟨0, 0⟩]
private def boxXLRLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨312673619148, 317483982520⟩, ⟨0, 0⟩]
private def boxXLRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨317483982520, 327104709263⟩, ⟨0, 0⟩]
private def boxXLRLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨317483982520, 322294345891⟩, ⟨0, 0⟩]
private def boxXLRLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨322294345891, 327104709263⟩, ⟨0, 0⟩]
private def boxXLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨327104709263, 346346162749⟩, ⟨0, 0⟩]
private def boxXLRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨327104709263, 336725436006⟩, ⟨0, 0⟩]
private def boxXLRLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨327104709263, 331915072634⟩, ⟨0, 0⟩]
private def boxXLRLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨331915072634, 336725436006⟩, ⟨0, 0⟩]
private def boxXLRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨336725436006, 346346162749⟩, ⟨0, 0⟩]
private def boxXLRLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨336725436006, 341535799377⟩, ⟨0, 0⟩]
private def boxXLRLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨341535799377, 346346162749⟩, ⟨0, 0⟩]
private def boxXLRLLR : Box 3 := ![⟨0, 0⟩, ⟨346346162749, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨346346162749, 365587616235⟩, ⟨0, 0⟩]
private def boxXLRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨346346162749, 355966889492⟩, ⟨0, 0⟩]
private def boxXLRLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨346346162749, 351156526120⟩, ⟨0, 0⟩]
private def boxXLRLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨351156526120, 355966889492⟩, ⟨0, 0⟩]
private def boxXLRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨355966889492, 365587616235⟩, ⟨0, 0⟩]
private def boxXLRLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨355966889492, 360777252863⟩, ⟨0, 0⟩]
private def boxXLRLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨360777252863, 365587616235⟩, ⟨0, 0⟩]
private def boxXLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨365587616235, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨365587616235, 375208342978⟩, ⟨0, 0⟩]
private def boxXLRLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨365587616235, 370397979606⟩, ⟨0, 0⟩]
private def boxXLRLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨370397979606, 375208342978⟩, ⟨0, 0⟩]
private def boxXLRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨375208342978, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨375208342978, 380018706349⟩, ⟨0, 0⟩]
private def boxXLRLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨380018706349, 384829069721⟩, ⟨0, 0⟩]

private theorem leavesXLRLLLLLL : acceptedLeaves test 24 boxXLRLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLLLR : acceptedLeaves test 24 boxXLRLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLLRL : acceptedLeaves test 24 boxXLRLLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLLRR : acceptedLeaves test 24 boxXLRLLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLRLL : acceptedLeaves test 24 boxXLRLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLRLR : acceptedLeaves test 24 boxXLRLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLRRL : acceptedLeaves test 24 boxXLRLLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLRRR : acceptedLeaves test 24 boxXLRLLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRLLL : acceptedLeaves test 24 boxXLRLLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRLLR : acceptedLeaves test 24 boxXLRLLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRLRL : acceptedLeaves test 24 boxXLRLLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRLRR : acceptedLeaves test 24 boxXLRLLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRRLL : acceptedLeaves test 24 boxXLRLLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRRLR : acceptedLeaves test 24 boxXLRLLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRRRL : acceptedLeaves test 24 boxXLRLLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLRRRR : acceptedLeaves test 24 boxXLRLLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRLLLLL : acceptedLeaves test 25 boxXLRLLLLL = some 16 := by
  join_triangle_counts leavesXLRLLLLLL, leavesXLRLLLLLR

private theorem leavesXLRLLLLR : acceptedLeaves test 25 boxXLRLLLLR = some 16 := by
  join_triangle_counts leavesXLRLLLLRL, leavesXLRLLLLRR

private theorem leavesXLRLLLRL : acceptedLeaves test 25 boxXLRLLLRL = some 16 := by
  join_triangle_counts leavesXLRLLLRLL, leavesXLRLLLRLR

private theorem leavesXLRLLLRR : acceptedLeaves test 25 boxXLRLLLRR = some 16 := by
  join_triangle_counts leavesXLRLLLRRL, leavesXLRLLLRRR

private theorem leavesXLRLLRLL : acceptedLeaves test 25 boxXLRLLRLL = some 16 := by
  join_triangle_counts leavesXLRLLRLLL, leavesXLRLLRLLR

private theorem leavesXLRLLRLR : acceptedLeaves test 25 boxXLRLLRLR = some 16 := by
  join_triangle_counts leavesXLRLLRLRL, leavesXLRLLRLRR

private theorem leavesXLRLLRRL : acceptedLeaves test 25 boxXLRLLRRL = some 16 := by
  join_triangle_counts leavesXLRLLRRLL, leavesXLRLLRRLR

private theorem leavesXLRLLRRR : acceptedLeaves test 25 boxXLRLLRRR = some 16 := by
  join_triangle_counts leavesXLRLLRRRL, leavesXLRLLRRRR

private theorem leavesXLRLLLL : acceptedLeaves test 26 boxXLRLLLL = some 32 := by
  join_triangle_counts leavesXLRLLLLL, leavesXLRLLLLR

private theorem leavesXLRLLLR : acceptedLeaves test 26 boxXLRLLLR = some 32 := by
  join_triangle_counts leavesXLRLLLRL, leavesXLRLLLRR

private theorem leavesXLRLLRL : acceptedLeaves test 26 boxXLRLLRL = some 32 := by
  join_triangle_counts leavesXLRLLRLL, leavesXLRLLRLR

private theorem leavesXLRLLRR : acceptedLeaves test 26 boxXLRLLRR = some 32 := by
  join_triangle_counts leavesXLRLLRRL, leavesXLRLLRRR

private theorem leavesXLRLLL : acceptedLeaves test 27 boxXLRLLL = some 64 := by
  join_triangle_counts leavesXLRLLLL, leavesXLRLLLR

private theorem leavesXLRLLR : acceptedLeaves test 27 boxXLRLLR = some 64 := by
  join_triangle_counts leavesXLRLLRL, leavesXLRLLRR

private theorem leavesXLRLL : acceptedLeaves test 28 boxXLRLL = some 128 := by
  join_triangle_counts leavesXLRLLL, leavesXLRLLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLRLL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightLeftLeft
