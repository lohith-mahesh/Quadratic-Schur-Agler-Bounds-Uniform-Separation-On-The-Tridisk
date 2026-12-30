import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftRightLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLRL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 788899592929⟩, ⟨0, 0⟩]
private def boxXRLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 779278866186⟩, ⟨0, 0⟩]
private def boxXRLRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 774468502814⟩, ⟨0, 0⟩]
private def boxXRLRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨774468502814, 779278866186⟩, ⟨0, 0⟩]
private def boxXRLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨779278866186, 788899592929⟩, ⟨0, 0⟩]
private def boxXRLRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨779278866186, 784089229557⟩, ⟨0, 0⟩]
private def boxXRLRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨784089229557, 788899592929⟩, ⟨0, 0⟩]
private def boxXRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨788899592929, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨788899592929, 798520319672⟩, ⟨0, 0⟩]
private def boxXRLRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨788899592929, 793709956300⟩, ⟨0, 0⟩]
private def boxXRLRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨793709956300, 798520319672⟩, ⟨0, 0⟩]
private def boxXRLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨798520319672, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨798520319672, 803330683043⟩, ⟨0, 0⟩]
private def boxXRLRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨803330683043, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLRLR : Box 3 := ![⟨0, 0⟩, ⟨808141046415, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨808141046415, 827382499901⟩, ⟨0, 0⟩]
private def boxXRLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨808141046415, 817761773158⟩, ⟨0, 0⟩]
private def boxXRLRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨808141046415, 812951409786⟩, ⟨0, 0⟩]
private def boxXRLRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨812951409786, 817761773158⟩, ⟨0, 0⟩]
private def boxXRLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨817761773158, 827382499901⟩, ⟨0, 0⟩]
private def boxXRLRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨817761773158, 822572136529⟩, ⟨0, 0⟩]
private def boxXRLRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨822572136529, 827382499901⟩, ⟨0, 0⟩]
private def boxXRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨827382499901, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨827382499901, 837003226644⟩, ⟨0, 0⟩]
private def boxXRLRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨827382499901, 832192863272⟩, ⟨0, 0⟩]
private def boxXRLRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨832192863272, 837003226644⟩, ⟨0, 0⟩]
private def boxXRLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨837003226644, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨837003226644, 841813590015⟩, ⟨0, 0⟩]
private def boxXRLRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨841813590015, 846623953387⟩, ⟨0, 0⟩]

private theorem leavesXRLRLLLLL : acceptedLeaves test 24 boxXRLRLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLR : acceptedLeaves test 24 boxXRLRLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRL : acceptedLeaves test 24 boxXRLRLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRR : acceptedLeaves test 24 boxXRLRLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLRLL : acceptedLeaves test 24 boxXRLRLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLRLR : acceptedLeaves test 24 boxXRLRLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLRRL : acceptedLeaves test 24 boxXRLRLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLRRR : acceptedLeaves test 24 boxXRLRLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLL : acceptedLeaves test 24 boxXRLRLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLR : acceptedLeaves test 24 boxXRLRLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRL : acceptedLeaves test 24 boxXRLRLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRR : acceptedLeaves test 24 boxXRLRLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRRLL : acceptedLeaves test 24 boxXRLRLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRRLR : acceptedLeaves test 24 boxXRLRLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRRRL : acceptedLeaves test 24 boxXRLRLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLRRRR : acceptedLeaves test 24 boxXRLRLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLRLLLL : acceptedLeaves test 25 boxXRLRLLLL = some 16 := by
  join_triangle_counts leavesXRLRLLLLL, leavesXRLRLLLLR

private theorem leavesXRLRLLLR : acceptedLeaves test 25 boxXRLRLLLR = some 16 := by
  join_triangle_counts leavesXRLRLLLRL, leavesXRLRLLLRR

private theorem leavesXRLRLLRL : acceptedLeaves test 25 boxXRLRLLRL = some 16 := by
  join_triangle_counts leavesXRLRLLRLL, leavesXRLRLLRLR

private theorem leavesXRLRLLRR : acceptedLeaves test 25 boxXRLRLLRR = some 16 := by
  join_triangle_counts leavesXRLRLLRRL, leavesXRLRLLRRR

private theorem leavesXRLRLRLL : acceptedLeaves test 25 boxXRLRLRLL = some 16 := by
  join_triangle_counts leavesXRLRLRLLL, leavesXRLRLRLLR

private theorem leavesXRLRLRLR : acceptedLeaves test 25 boxXRLRLRLR = some 16 := by
  join_triangle_counts leavesXRLRLRLRL, leavesXRLRLRLRR

private theorem leavesXRLRLRRL : acceptedLeaves test 25 boxXRLRLRRL = some 16 := by
  join_triangle_counts leavesXRLRLRRLL, leavesXRLRLRRLR

private theorem leavesXRLRLRRR : acceptedLeaves test 25 boxXRLRLRRR = some 16 := by
  join_triangle_counts leavesXRLRLRRRL, leavesXRLRLRRRR

private theorem leavesXRLRLLL : acceptedLeaves test 26 boxXRLRLLL = some 32 := by
  join_triangle_counts leavesXRLRLLLL, leavesXRLRLLLR

private theorem leavesXRLRLLR : acceptedLeaves test 26 boxXRLRLLR = some 32 := by
  join_triangle_counts leavesXRLRLLRL, leavesXRLRLLRR

private theorem leavesXRLRLRL : acceptedLeaves test 26 boxXRLRLRL = some 32 := by
  join_triangle_counts leavesXRLRLRLL, leavesXRLRLRLR

private theorem leavesXRLRLRR : acceptedLeaves test 26 boxXRLRLRR = some 32 := by
  join_triangle_counts leavesXRLRLRRL, leavesXRLRLRRR

private theorem leavesXRLRLL : acceptedLeaves test 27 boxXRLRLL = some 64 := by
  join_triangle_counts leavesXRLRLLL, leavesXRLRLLR

private theorem leavesXRLRLR : acceptedLeaves test 27 boxXRLRLR = some 64 := by
  join_triangle_counts leavesXRLRLRL, leavesXRLRLRR

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 128 := by
  join_triangle_counts leavesXRLRLL, leavesXRLRLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩] = some 128 :=
  leavesXRLRL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftRightLeft
