import Tridisk.Certificates.TriangleTraversal.LiteralCheck
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftLeftLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftLeftLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftLeftRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftLeftRightRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftRightLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftRightLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftRightRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeLeftRightRightRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightLeftLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightLeftLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightLeftRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightLeftRightRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightRightLeftLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightRightLeftRight
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightRightRightLeft
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlopeRightRightRightRight

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplay
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxX : Box 3 := ![⟨0, 0⟩, ⟨0, 1231453023110⟩, ⟨0, 0⟩]
private def boxXL : Box 3 := ![⟨0, 0⟩, ⟨0, 615726511555⟩, ⟨0, 0⟩]
private def boxXLL : Box 3 := ![⟨0, 0⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLR : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLR : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRL : Box 3 := ![⟨0, 0⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLRR : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLR : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRLL : Box 3 := ![⟨0, 0⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLRLR : Box 3 := ![⟨0, 0⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLRR : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLRRL : Box 3 := ![⟨0, 0⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLRRR : Box 3 := ![⟨0, 0⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXR : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLR : Box 3 := ![⟨0, 0⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLR : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLRL : Box 3 := ![⟨0, 0⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLRR : Box 3 := ![⟨0, 0⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRR : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRLL : Box 3 := ![⟨0, 0⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRRLR : Box 3 := ![⟨0, 0⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRRR : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRRRL : Box 3 := ![⟨0, 0⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRRRR : Box 3 := ![⟨0, 0⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 128 := by
  exact EpsilonSlopeReplayLeftLeftLeftLeft.count

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 128 := by
  exact EpsilonSlopeReplayLeftLeftLeftRight.count

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 128 := by
  exact EpsilonSlopeReplayLeftLeftRightLeft.count

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 128 := by
  exact EpsilonSlopeReplayLeftLeftRightRight.count

private theorem leavesXLRLL : acceptedLeaves test 28 boxXLRLL = some 128 := by
  exact EpsilonSlopeReplayLeftRightLeftLeft.count

private theorem leavesXLRLR : acceptedLeaves test 28 boxXLRLR = some 128 := by
  exact EpsilonSlopeReplayLeftRightLeftRight.count

private theorem leavesXLRRL : acceptedLeaves test 28 boxXLRRL = some 128 := by
  exact EpsilonSlopeReplayLeftRightRightLeft.count

private theorem leavesXLRRR : acceptedLeaves test 28 boxXLRRR = some 128 := by
  exact EpsilonSlopeReplayLeftRightRightRight.count

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 128 := by
  exact EpsilonSlopeReplayRightLeftLeftLeft.count

private theorem leavesXRLLR : acceptedLeaves test 28 boxXRLLR = some 128 := by
  exact EpsilonSlopeReplayRightLeftLeftRight.count

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 128 := by
  exact EpsilonSlopeReplayRightLeftRightLeft.count

private theorem leavesXRLRR : acceptedLeaves test 28 boxXRLRR = some 128 := by
  exact EpsilonSlopeReplayRightLeftRightRight.count

private theorem leavesXRRLL : acceptedLeaves test 28 boxXRRLL = some 128 := by
  exact EpsilonSlopeReplayRightRightLeftLeft.count

private theorem leavesXRRLR : acceptedLeaves test 28 boxXRRLR = some 96 := by
  exact EpsilonSlopeReplayRightRightLeftRight.count

private theorem leavesXRRRL : acceptedLeaves test 28 boxXRRRL = some 64 := by
  exact EpsilonSlopeReplayRightRightRightLeft.count

private theorem leavesXRRRR : acceptedLeaves test 28 boxXRRRR = some 64 := by
  exact EpsilonSlopeReplayRightRightRightRight.count

private theorem leavesXLLL : acceptedLeaves test 29 boxXLLL = some 256 := by
  join_triangle_counts leavesXLLLL, leavesXLLLR

private theorem leavesXLLR : acceptedLeaves test 29 boxXLLR = some 256 := by
  join_triangle_counts leavesXLLRL, leavesXLLRR

private theorem leavesXLRL : acceptedLeaves test 29 boxXLRL = some 256 := by
  join_triangle_counts leavesXLRLL, leavesXLRLR

private theorem leavesXLRR : acceptedLeaves test 29 boxXLRR = some 256 := by
  join_triangle_counts leavesXLRRL, leavesXLRRR

private theorem leavesXRLL : acceptedLeaves test 29 boxXRLL = some 256 := by
  join_triangle_counts leavesXRLLL, leavesXRLLR

private theorem leavesXRLR : acceptedLeaves test 29 boxXRLR = some 256 := by
  join_triangle_counts leavesXRLRL, leavesXRLRR

private theorem leavesXRRL : acceptedLeaves test 29 boxXRRL = some 224 := by
  join_triangle_counts leavesXRRLL, leavesXRRLR

private theorem leavesXRRR : acceptedLeaves test 29 boxXRRR = some 128 := by
  join_triangle_counts leavesXRRRL, leavesXRRRR

private theorem leavesXLL : acceptedLeaves test 30 boxXLL = some 512 := by
  join_triangle_counts leavesXLLL, leavesXLLR

private theorem leavesXLR : acceptedLeaves test 30 boxXLR = some 512 := by
  join_triangle_counts leavesXLRL, leavesXLRR

private theorem leavesXRL : acceptedLeaves test 30 boxXRL = some 512 := by
  join_triangle_counts leavesXRLL, leavesXRLR

private theorem leavesXRR : acceptedLeaves test 30 boxXRR = some 352 := by
  join_triangle_counts leavesXRRL, leavesXRRR

private theorem leavesXL : acceptedLeaves test 31 boxXL = some 1024 := by
  join_triangle_counts leavesXLL, leavesXLR

private theorem leavesXR : acceptedLeaves test 31 boxXR = some 864 := by
  join_triangle_counts leavesXRL, leavesXRR

private theorem leavesX : acceptedLeaves test 32 boxX = some 1888 := by
  join_triangle_counts leavesXL, leavesXR

theorem count : check .epsilonSlope = some 1888 := by
  have h : initialBox test = boxX := by
    funext j
    fin_cases j <;> rfl
  change acceptedLeaves test 32 (initialBox test) = _
  rw [h]
  exact leavesX

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplay
