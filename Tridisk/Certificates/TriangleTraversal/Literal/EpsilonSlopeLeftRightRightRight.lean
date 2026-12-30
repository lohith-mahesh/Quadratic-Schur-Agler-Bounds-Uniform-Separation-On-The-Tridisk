import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightRightRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLRRR : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRRL : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 577243604582⟩, ⟨0, 0⟩]
private def boxXLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 558002151096⟩, ⟨0, 0⟩]
private def boxXLRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 548381424353⟩, ⟨0, 0⟩]
private def boxXLRRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 543571060981⟩, ⟨0, 0⟩]
private def boxXLRRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨543571060981, 548381424353⟩, ⟨0, 0⟩]
private def boxXLRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨548381424353, 558002151096⟩, ⟨0, 0⟩]
private def boxXLRRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨548381424353, 553191787724⟩, ⟨0, 0⟩]
private def boxXLRRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨553191787724, 558002151096⟩, ⟨0, 0⟩]
private def boxXLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨558002151096, 577243604582⟩, ⟨0, 0⟩]
private def boxXLRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨558002151096, 567622877839⟩, ⟨0, 0⟩]
private def boxXLRRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨558002151096, 562812514467⟩, ⟨0, 0⟩]
private def boxXLRRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨562812514467, 567622877839⟩, ⟨0, 0⟩]
private def boxXLRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨567622877839, 577243604582⟩, ⟨0, 0⟩]
private def boxXLRRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨567622877839, 572433241210⟩, ⟨0, 0⟩]
private def boxXLRRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨572433241210, 577243604582⟩, ⟨0, 0⟩]
private def boxXLRRRR : Box 3 := ![⟨0, 0⟩, ⟨577243604582, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨577243604582, 596485058068⟩, ⟨0, 0⟩]
private def boxXLRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨577243604582, 586864331325⟩, ⟨0, 0⟩]
private def boxXLRRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨577243604582, 582053967953⟩, ⟨0, 0⟩]
private def boxXLRRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨582053967953, 586864331325⟩, ⟨0, 0⟩]
private def boxXLRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨586864331325, 596485058068⟩, ⟨0, 0⟩]
private def boxXLRRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨586864331325, 591674694696⟩, ⟨0, 0⟩]
private def boxXLRRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨591674694696, 596485058068⟩, ⟨0, 0⟩]
private def boxXLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨596485058068, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨596485058068, 606105784811⟩, ⟨0, 0⟩]
private def boxXLRRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨596485058068, 601295421439⟩, ⟨0, 0⟩]
private def boxXLRRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨601295421439, 606105784811⟩, ⟨0, 0⟩]
private def boxXLRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨606105784811, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨606105784811, 610916148183⟩, ⟨0, 0⟩]
private def boxXLRRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨610916148183, 615726511555⟩, ⟨0, 0⟩]

private theorem leavesXLRRRLLLL : acceptedLeaves test 24 boxXLRRRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLLLR : acceptedLeaves test 24 boxXLRRRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLLRL : acceptedLeaves test 24 boxXLRRRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLLRR : acceptedLeaves test 24 boxXLRRRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLRLL : acceptedLeaves test 24 boxXLRRRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLRLR : acceptedLeaves test 24 boxXLRRRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLRRL : acceptedLeaves test 24 boxXLRRRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLRRR : acceptedLeaves test 24 boxXLRRRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRLLL : acceptedLeaves test 24 boxXLRRRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRLLR : acceptedLeaves test 24 boxXLRRRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRLRL : acceptedLeaves test 24 boxXLRRRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRLRR : acceptedLeaves test 24 boxXLRRRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRRLL : acceptedLeaves test 24 boxXLRRRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRRLR : acceptedLeaves test 24 boxXLRRRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRRRL : acceptedLeaves test 24 boxXLRRRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRRRRR : acceptedLeaves test 24 boxXLRRRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLRRRLLL : acceptedLeaves test 25 boxXLRRRLLL = some 16 := by
  join_triangle_counts leavesXLRRRLLLL, leavesXLRRRLLLR

private theorem leavesXLRRRLLR : acceptedLeaves test 25 boxXLRRRLLR = some 16 := by
  join_triangle_counts leavesXLRRRLLRL, leavesXLRRRLLRR

private theorem leavesXLRRRLRL : acceptedLeaves test 25 boxXLRRRLRL = some 16 := by
  join_triangle_counts leavesXLRRRLRLL, leavesXLRRRLRLR

private theorem leavesXLRRRLRR : acceptedLeaves test 25 boxXLRRRLRR = some 16 := by
  join_triangle_counts leavesXLRRRLRRL, leavesXLRRRLRRR

private theorem leavesXLRRRRLL : acceptedLeaves test 25 boxXLRRRRLL = some 16 := by
  join_triangle_counts leavesXLRRRRLLL, leavesXLRRRRLLR

private theorem leavesXLRRRRLR : acceptedLeaves test 25 boxXLRRRRLR = some 16 := by
  join_triangle_counts leavesXLRRRRLRL, leavesXLRRRRLRR

private theorem leavesXLRRRRRL : acceptedLeaves test 25 boxXLRRRRRL = some 16 := by
  join_triangle_counts leavesXLRRRRRLL, leavesXLRRRRRLR

private theorem leavesXLRRRRRR : acceptedLeaves test 25 boxXLRRRRRR = some 16 := by
  join_triangle_counts leavesXLRRRRRRL, leavesXLRRRRRRR

private theorem leavesXLRRRLL : acceptedLeaves test 26 boxXLRRRLL = some 32 := by
  join_triangle_counts leavesXLRRRLLL, leavesXLRRRLLR

private theorem leavesXLRRRLR : acceptedLeaves test 26 boxXLRRRLR = some 32 := by
  join_triangle_counts leavesXLRRRLRL, leavesXLRRRLRR

private theorem leavesXLRRRRL : acceptedLeaves test 26 boxXLRRRRL = some 32 := by
  join_triangle_counts leavesXLRRRRLL, leavesXLRRRRLR

private theorem leavesXLRRRRR : acceptedLeaves test 26 boxXLRRRRR = some 32 := by
  join_triangle_counts leavesXLRRRRRL, leavesXLRRRRRR

private theorem leavesXLRRRL : acceptedLeaves test 27 boxXLRRRL = some 64 := by
  join_triangle_counts leavesXLRRRLL, leavesXLRRRLR

private theorem leavesXLRRRR : acceptedLeaves test 27 boxXLRRRR = some 64 := by
  join_triangle_counts leavesXLRRRRL, leavesXLRRRRR

private theorem leavesXLRRR : acceptedLeaves test 28 boxXLRRR = some 128 := by
  join_triangle_counts leavesXLRRRL, leavesXLRRRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLRRR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftRightRightRight
