import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftRightLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLRL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 173173081374⟩, ⟨0, 0⟩]
private def boxXLLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 163552354631⟩, ⟨0, 0⟩]
private def boxXLLRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 158741991259⟩, ⟨0, 0⟩]
private def boxXLLRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨158741991259, 163552354631⟩, ⟨0, 0⟩]
private def boxXLLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨163552354631, 173173081374⟩, ⟨0, 0⟩]
private def boxXLLRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨163552354631, 168362718002⟩, ⟨0, 0⟩]
private def boxXLLRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨168362718002, 173173081374⟩, ⟨0, 0⟩]
private def boxXLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨173173081374, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨173173081374, 182793808117⟩, ⟨0, 0⟩]
private def boxXLLRLLRLL : Box 3 := ![⟨0, 0⟩, ⟨173173081374, 177983444745⟩, ⟨0, 0⟩]
private def boxXLLRLLRLR : Box 3 := ![⟨0, 0⟩, ⟨177983444745, 182793808117⟩, ⟨0, 0⟩]
private def boxXLLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨182793808117, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLRLLRRL : Box 3 := ![⟨0, 0⟩, ⟨182793808117, 187604171488⟩, ⟨0, 0⟩]
private def boxXLLRLLRRR : Box 3 := ![⟨0, 0⟩, ⟨187604171488, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLRLR : Box 3 := ![⟨0, 0⟩, ⟨192414534860, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨192414534860, 211655988346⟩, ⟨0, 0⟩]
private def boxXLLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨192414534860, 202035261603⟩, ⟨0, 0⟩]
private def boxXLLRLRLLL : Box 3 := ![⟨0, 0⟩, ⟨192414534860, 197224898231⟩, ⟨0, 0⟩]
private def boxXLLRLRLLR : Box 3 := ![⟨0, 0⟩, ⟨197224898231, 202035261603⟩, ⟨0, 0⟩]
private def boxXLLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨202035261603, 211655988346⟩, ⟨0, 0⟩]
private def boxXLLRLRLRL : Box 3 := ![⟨0, 0⟩, ⟨202035261603, 206845624974⟩, ⟨0, 0⟩]
private def boxXLLRLRLRR : Box 3 := ![⟨0, 0⟩, ⟨206845624974, 211655988346⟩, ⟨0, 0⟩]
private def boxXLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨211655988346, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨211655988346, 221276715089⟩, ⟨0, 0⟩]
private def boxXLLRLRRLL : Box 3 := ![⟨0, 0⟩, ⟨211655988346, 216466351717⟩, ⟨0, 0⟩]
private def boxXLLRLRRLR : Box 3 := ![⟨0, 0⟩, ⟨216466351717, 221276715089⟩, ⟨0, 0⟩]
private def boxXLLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨221276715089, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRLRRRL : Box 3 := ![⟨0, 0⟩, ⟨221276715089, 226087078460⟩, ⟨0, 0⟩]
private def boxXLLRLRRRR : Box 3 := ![⟨0, 0⟩, ⟨226087078460, 230897441832⟩, ⟨0, 0⟩]

private theorem leavesXLLRLLLLL : acceptedLeaves test 24 boxXLLRLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLR : acceptedLeaves test 24 boxXLLRLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRL : acceptedLeaves test 24 boxXLLRLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRR : acceptedLeaves test 24 boxXLLRLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLRLL : acceptedLeaves test 24 boxXLLRLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLRLR : acceptedLeaves test 24 boxXLLRLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLRRL : acceptedLeaves test 24 boxXLLRLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLRRR : acceptedLeaves test 24 boxXLLRLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLL : acceptedLeaves test 24 boxXLLRLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLR : acceptedLeaves test 24 boxXLLRLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRL : acceptedLeaves test 24 boxXLLRLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRR : acceptedLeaves test 24 boxXLLRLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRRLL : acceptedLeaves test 24 boxXLLRLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRRLR : acceptedLeaves test 24 boxXLLRLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRRRL : acceptedLeaves test 24 boxXLLRLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLRRRR : acceptedLeaves test 24 boxXLLRLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLL : acceptedLeaves test 25 boxXLLRLLLL = some 16 := by
  join_triangle_counts leavesXLLRLLLLL, leavesXLLRLLLLR

private theorem leavesXLLRLLLR : acceptedLeaves test 25 boxXLLRLLLR = some 16 := by
  join_triangle_counts leavesXLLRLLLRL, leavesXLLRLLLRR

private theorem leavesXLLRLLRL : acceptedLeaves test 25 boxXLLRLLRL = some 16 := by
  join_triangle_counts leavesXLLRLLRLL, leavesXLLRLLRLR

private theorem leavesXLLRLLRR : acceptedLeaves test 25 boxXLLRLLRR = some 16 := by
  join_triangle_counts leavesXLLRLLRRL, leavesXLLRLLRRR

private theorem leavesXLLRLRLL : acceptedLeaves test 25 boxXLLRLRLL = some 16 := by
  join_triangle_counts leavesXLLRLRLLL, leavesXLLRLRLLR

private theorem leavesXLLRLRLR : acceptedLeaves test 25 boxXLLRLRLR = some 16 := by
  join_triangle_counts leavesXLLRLRLRL, leavesXLLRLRLRR

private theorem leavesXLLRLRRL : acceptedLeaves test 25 boxXLLRLRRL = some 16 := by
  join_triangle_counts leavesXLLRLRRLL, leavesXLLRLRRLR

private theorem leavesXLLRLRRR : acceptedLeaves test 25 boxXLLRLRRR = some 16 := by
  join_triangle_counts leavesXLLRLRRRL, leavesXLLRLRRRR

private theorem leavesXLLRLLL : acceptedLeaves test 26 boxXLLRLLL = some 32 := by
  join_triangle_counts leavesXLLRLLLL, leavesXLLRLLLR

private theorem leavesXLLRLLR : acceptedLeaves test 26 boxXLLRLLR = some 32 := by
  join_triangle_counts leavesXLLRLLRL, leavesXLLRLLRR

private theorem leavesXLLRLRL : acceptedLeaves test 26 boxXLLRLRL = some 32 := by
  join_triangle_counts leavesXLLRLRLL, leavesXLLRLRLR

private theorem leavesXLLRLRR : acceptedLeaves test 26 boxXLLRLRR = some 32 := by
  join_triangle_counts leavesXLLRLRRL, leavesXLLRLRRR

private theorem leavesXLLRLL : acceptedLeaves test 27 boxXLLRLL = some 64 := by
  join_triangle_counts leavesXLLRLLL, leavesXLLRLLR

private theorem leavesXLLRLR : acceptedLeaves test 27 boxXLLRLR = some 64 := by
  join_triangle_counts leavesXLLRLRL, leavesXLLRLRR

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 128 := by
  join_triangle_counts leavesXLLRLL, leavesXLLRLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLLRL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftRightLeft
