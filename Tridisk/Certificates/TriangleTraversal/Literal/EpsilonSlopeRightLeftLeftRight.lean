import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftLeftRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLLR : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLRL : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 711933778985⟩, ⟨0, 0⟩]
private def boxXRLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 702313052242⟩, ⟨0, 0⟩]
private def boxXRLLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 697502688870⟩, ⟨0, 0⟩]
private def boxXRLLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨697502688870, 702313052242⟩, ⟨0, 0⟩]
private def boxXRLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨702313052242, 711933778985⟩, ⟨0, 0⟩]
private def boxXRLLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨702313052242, 707123415613⟩, ⟨0, 0⟩]
private def boxXRLLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨707123415613, 711933778985⟩, ⟨0, 0⟩]
private def boxXRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨711933778985, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨711933778985, 721554505728⟩, ⟨0, 0⟩]
private def boxXRLLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨711933778985, 716744142356⟩, ⟨0, 0⟩]
private def boxXRLLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨716744142356, 721554505728⟩, ⟨0, 0⟩]
private def boxXRLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨721554505728, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨721554505728, 726364869099⟩, ⟨0, 0⟩]
private def boxXRLLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨726364869099, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLRR : Box 3 := ![⟨0, 0⟩, ⟨731175232471, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨731175232471, 750416685957⟩, ⟨0, 0⟩]
private def boxXRLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨731175232471, 740795959214⟩, ⟨0, 0⟩]
private def boxXRLLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨731175232471, 735985595842⟩, ⟨0, 0⟩]
private def boxXRLLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨735985595842, 740795959214⟩, ⟨0, 0⟩]
private def boxXRLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨740795959214, 750416685957⟩, ⟨0, 0⟩]
private def boxXRLLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨740795959214, 745606322585⟩, ⟨0, 0⟩]
private def boxXRLLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨745606322585, 750416685957⟩, ⟨0, 0⟩]
private def boxXRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨750416685957, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨750416685957, 760037412700⟩, ⟨0, 0⟩]
private def boxXRLLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨750416685957, 755227049328⟩, ⟨0, 0⟩]
private def boxXRLLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨755227049328, 760037412700⟩, ⟨0, 0⟩]
private def boxXRLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨760037412700, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨760037412700, 764847776071⟩, ⟨0, 0⟩]
private def boxXRLLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨764847776071, 769658139443⟩, ⟨0, 0⟩]

private theorem leavesXRLLRLLLL : acceptedLeaves test 24 boxXRLLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLLLR : acceptedLeaves test 24 boxXRLLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLLRL : acceptedLeaves test 24 boxXRLLRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLLRR : acceptedLeaves test 24 boxXRLLRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLRLL : acceptedLeaves test 24 boxXRLLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLRLR : acceptedLeaves test 24 boxXRLLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLRRL : acceptedLeaves test 24 boxXRLLRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLRRR : acceptedLeaves test 24 boxXRLLRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRLLL : acceptedLeaves test 24 boxXRLLRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRLLR : acceptedLeaves test 24 boxXRLLRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRLRL : acceptedLeaves test 24 boxXRLLRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRLRR : acceptedLeaves test 24 boxXRLLRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRRLL : acceptedLeaves test 24 boxXRLLRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRRLR : acceptedLeaves test 24 boxXRLLRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRRRL : acceptedLeaves test 24 boxXRLLRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRRRRR : acceptedLeaves test 24 boxXRLLRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLRLLL : acceptedLeaves test 25 boxXRLLRLLL = some 16 := by
  join_triangle_counts leavesXRLLRLLLL, leavesXRLLRLLLR

private theorem leavesXRLLRLLR : acceptedLeaves test 25 boxXRLLRLLR = some 16 := by
  join_triangle_counts leavesXRLLRLLRL, leavesXRLLRLLRR

private theorem leavesXRLLRLRL : acceptedLeaves test 25 boxXRLLRLRL = some 16 := by
  join_triangle_counts leavesXRLLRLRLL, leavesXRLLRLRLR

private theorem leavesXRLLRLRR : acceptedLeaves test 25 boxXRLLRLRR = some 16 := by
  join_triangle_counts leavesXRLLRLRRL, leavesXRLLRLRRR

private theorem leavesXRLLRRLL : acceptedLeaves test 25 boxXRLLRRLL = some 16 := by
  join_triangle_counts leavesXRLLRRLLL, leavesXRLLRRLLR

private theorem leavesXRLLRRLR : acceptedLeaves test 25 boxXRLLRRLR = some 16 := by
  join_triangle_counts leavesXRLLRRLRL, leavesXRLLRRLRR

private theorem leavesXRLLRRRL : acceptedLeaves test 25 boxXRLLRRRL = some 16 := by
  join_triangle_counts leavesXRLLRRRLL, leavesXRLLRRRLR

private theorem leavesXRLLRRRR : acceptedLeaves test 25 boxXRLLRRRR = some 16 := by
  join_triangle_counts leavesXRLLRRRRL, leavesXRLLRRRRR

private theorem leavesXRLLRLL : acceptedLeaves test 26 boxXRLLRLL = some 32 := by
  join_triangle_counts leavesXRLLRLLL, leavesXRLLRLLR

private theorem leavesXRLLRLR : acceptedLeaves test 26 boxXRLLRLR = some 32 := by
  join_triangle_counts leavesXRLLRLRL, leavesXRLLRLRR

private theorem leavesXRLLRRL : acceptedLeaves test 26 boxXRLLRRL = some 32 := by
  join_triangle_counts leavesXRLLRRLL, leavesXRLLRRLR

private theorem leavesXRLLRRR : acceptedLeaves test 26 boxXRLLRRR = some 32 := by
  join_triangle_counts leavesXRLLRRRL, leavesXRLLRRRR

private theorem leavesXRLLRL : acceptedLeaves test 27 boxXRLLRL = some 64 := by
  join_triangle_counts leavesXRLLRLL, leavesXRLLRLR

private theorem leavesXRLLRR : acceptedLeaves test 27 boxXRLLRR = some 64 := by
  join_triangle_counts leavesXRLLRRL, leavesXRLLRRR

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 128 := by
  join_triangle_counts leavesXRLLRL, leavesXRLLRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩] = some 128 :=
  leavesXRLLR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftLeftRight
