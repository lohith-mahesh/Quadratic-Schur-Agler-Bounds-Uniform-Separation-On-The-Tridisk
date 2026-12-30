import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightLeftLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRRLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 962072674304⟩, ⟨0, 0⟩]
private def boxXRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 942831220818⟩, ⟨0, 0⟩]
private def boxXRRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 933210494075⟩, ⟨0, 0⟩]
private def boxXRRLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 928400130703⟩, ⟨0, 0⟩]
private def boxXRRLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨928400130703, 933210494075⟩, ⟨0, 0⟩]
private def boxXRRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨933210494075, 942831220818⟩, ⟨0, 0⟩]
private def boxXRRLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨933210494075, 938020857446⟩, ⟨0, 0⟩]
private def boxXRRLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨938020857446, 942831220818⟩, ⟨0, 0⟩]
private def boxXRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨942831220818, 962072674304⟩, ⟨0, 0⟩]
private def boxXRRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨942831220818, 952451947561⟩, ⟨0, 0⟩]
private def boxXRRLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨942831220818, 947641584189⟩, ⟨0, 0⟩]
private def boxXRRLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨947641584189, 952451947561⟩, ⟨0, 0⟩]
private def boxXRRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨952451947561, 962072674304⟩, ⟨0, 0⟩]
private def boxXRRLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨952451947561, 957262310932⟩, ⟨0, 0⟩]
private def boxXRRLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨957262310932, 962072674304⟩, ⟨0, 0⟩]
private def boxXRRLLR : Box 3 := ![⟨0, 0⟩, ⟨962072674304, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨962072674304, 981314127790⟩, ⟨0, 0⟩]
private def boxXRRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨962072674304, 971693401047⟩, ⟨0, 0⟩]
private def boxXRRLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨962072674304, 966883037675⟩, ⟨0, 0⟩]
private def boxXRRLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨966883037675, 971693401047⟩, ⟨0, 0⟩]
private def boxXRRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨971693401047, 981314127790⟩, ⟨0, 0⟩]
private def boxXRRLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨971693401047, 976503764418⟩, ⟨0, 0⟩]
private def boxXRRLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨976503764418, 981314127790⟩, ⟨0, 0⟩]
private def boxXRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨981314127790, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨981314127790, 990934854533⟩, ⟨0, 0⟩]
private def boxXRRLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨981314127790, 986124491161⟩, ⟨0, 0⟩]
private def boxXRRLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨986124491161, 990934854533⟩, ⟨0, 0⟩]
private def boxXRRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨990934854533, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨990934854533, 995745217904⟩, ⟨0, 0⟩]
private def boxXRRLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨995745217904, 1000555581276⟩, ⟨0, 0⟩]

private theorem leavesXRRLLLLLL : acceptedLeaves test 24 boxXRRLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLLLR : acceptedLeaves test 24 boxXRRLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLLRL : acceptedLeaves test 24 boxXRRLLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLLRR : acceptedLeaves test 24 boxXRRLLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLRLL : acceptedLeaves test 24 boxXRRLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLRLR : acceptedLeaves test 24 boxXRRLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLRRL : acceptedLeaves test 24 boxXRRLLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLRRR : acceptedLeaves test 24 boxXRRLLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRLLL : acceptedLeaves test 24 boxXRRLLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRLLR : acceptedLeaves test 24 boxXRRLLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRLRL : acceptedLeaves test 24 boxXRRLLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRLRR : acceptedLeaves test 24 boxXRRLLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRRLL : acceptedLeaves test 24 boxXRRLLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRRLR : acceptedLeaves test 24 boxXRRLLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRRRL : acceptedLeaves test 24 boxXRRLLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLRRRR : acceptedLeaves test 24 boxXRRLLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRRLLLLL : acceptedLeaves test 25 boxXRRLLLLL = some 16 := by
  join_triangle_counts leavesXRRLLLLLL, leavesXRRLLLLLR

private theorem leavesXRRLLLLR : acceptedLeaves test 25 boxXRRLLLLR = some 16 := by
  join_triangle_counts leavesXRRLLLLRL, leavesXRRLLLLRR

private theorem leavesXRRLLLRL : acceptedLeaves test 25 boxXRRLLLRL = some 16 := by
  join_triangle_counts leavesXRRLLLRLL, leavesXRRLLLRLR

private theorem leavesXRRLLLRR : acceptedLeaves test 25 boxXRRLLLRR = some 16 := by
  join_triangle_counts leavesXRRLLLRRL, leavesXRRLLLRRR

private theorem leavesXRRLLRLL : acceptedLeaves test 25 boxXRRLLRLL = some 16 := by
  join_triangle_counts leavesXRRLLRLLL, leavesXRRLLRLLR

private theorem leavesXRRLLRLR : acceptedLeaves test 25 boxXRRLLRLR = some 16 := by
  join_triangle_counts leavesXRRLLRLRL, leavesXRRLLRLRR

private theorem leavesXRRLLRRL : acceptedLeaves test 25 boxXRRLLRRL = some 16 := by
  join_triangle_counts leavesXRRLLRRLL, leavesXRRLLRRLR

private theorem leavesXRRLLRRR : acceptedLeaves test 25 boxXRRLLRRR = some 16 := by
  join_triangle_counts leavesXRRLLRRRL, leavesXRRLLRRRR

private theorem leavesXRRLLLL : acceptedLeaves test 26 boxXRRLLLL = some 32 := by
  join_triangle_counts leavesXRRLLLLL, leavesXRRLLLLR

private theorem leavesXRRLLLR : acceptedLeaves test 26 boxXRRLLLR = some 32 := by
  join_triangle_counts leavesXRRLLLRL, leavesXRRLLLRR

private theorem leavesXRRLLRL : acceptedLeaves test 26 boxXRRLLRL = some 32 := by
  join_triangle_counts leavesXRRLLRLL, leavesXRRLLRLR

private theorem leavesXRRLLRR : acceptedLeaves test 26 boxXRRLLRR = some 32 := by
  join_triangle_counts leavesXRRLLRRL, leavesXRRLLRRR

private theorem leavesXRRLLL : acceptedLeaves test 27 boxXRRLLL = some 64 := by
  join_triangle_counts leavesXRRLLLL, leavesXRRLLLR

private theorem leavesXRRLLR : acceptedLeaves test 27 boxXRRLLR = some 64 := by
  join_triangle_counts leavesXRRLLRL, leavesXRRLLRR

private theorem leavesXRRLL : acceptedLeaves test 28 boxXRRLL = some 128 := by
  join_triangle_counts leavesXRRLLL, leavesXRRLLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩] = some 128 :=
  leavesXRRLL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightRightLeftLeft
