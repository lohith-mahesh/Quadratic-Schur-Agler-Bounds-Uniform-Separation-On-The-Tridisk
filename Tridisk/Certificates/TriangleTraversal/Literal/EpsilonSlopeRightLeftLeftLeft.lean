import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftLeftLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 634967965041⟩, ⟨0, 0⟩]
private def boxXRLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 625347238298⟩, ⟨0, 0⟩]
private def boxXRLLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨615726511555, 620536874926⟩, ⟨0, 0⟩]
private def boxXRLLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨620536874926, 625347238298⟩, ⟨0, 0⟩]
private def boxXRLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨625347238298, 634967965041⟩, ⟨0, 0⟩]
private def boxXRLLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨625347238298, 630157601669⟩, ⟨0, 0⟩]
private def boxXRLLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨630157601669, 634967965041⟩, ⟨0, 0⟩]
private def boxXRLLLLR : Box 3 := ![⟨0, 0⟩, ⟨634967965041, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨634967965041, 644588691784⟩, ⟨0, 0⟩]
private def boxXRLLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨634967965041, 639778328412⟩, ⟨0, 0⟩]
private def boxXRLLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨639778328412, 644588691784⟩, ⟨0, 0⟩]
private def boxXRLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨644588691784, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨644588691784, 649399055155⟩, ⟨0, 0⟩]
private def boxXRLLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨649399055155, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLR : Box 3 := ![⟨0, 0⟩, ⟨654209418527, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLRL : Box 3 := ![⟨0, 0⟩, ⟨654209418527, 673450872013⟩, ⟨0, 0⟩]
private def boxXRLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨654209418527, 663830145270⟩, ⟨0, 0⟩]
private def boxXRLLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨654209418527, 659019781898⟩, ⟨0, 0⟩]
private def boxXRLLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨659019781898, 663830145270⟩, ⟨0, 0⟩]
private def boxXRLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨663830145270, 673450872013⟩, ⟨0, 0⟩]
private def boxXRLLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨663830145270, 668640508641⟩, ⟨0, 0⟩]
private def boxXRLLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨668640508641, 673450872013⟩, ⟨0, 0⟩]
private def boxXRLLLRR : Box 3 := ![⟨0, 0⟩, ⟨673450872013, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨673450872013, 683071598756⟩, ⟨0, 0⟩]
private def boxXRLLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨673450872013, 678261235384⟩, ⟨0, 0⟩]
private def boxXRLLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨678261235384, 683071598756⟩, ⟨0, 0⟩]
private def boxXRLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨683071598756, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨683071598756, 687881962127⟩, ⟨0, 0⟩]
private def boxXRLLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨687881962127, 692692325499⟩, ⟨0, 0⟩]

private theorem leavesXRLLLLLLL : acceptedLeaves test 24 boxXRLLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLR : acceptedLeaves test 24 boxXRLLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRL : acceptedLeaves test 24 boxXRLLLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRR : acceptedLeaves test 24 boxXRLLLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLRLL : acceptedLeaves test 24 boxXRLLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLRLR : acceptedLeaves test 24 boxXRLLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLRRL : acceptedLeaves test 24 boxXRLLLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLRRR : acceptedLeaves test 24 boxXRLLLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLL : acceptedLeaves test 24 boxXRLLLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLR : acceptedLeaves test 24 boxXRLLLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRL : acceptedLeaves test 24 boxXRLLLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRR : acceptedLeaves test 24 boxXRLLLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRRLL : acceptedLeaves test 24 boxXRLLLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRRLR : acceptedLeaves test 24 boxXRLLLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRRRL : acceptedLeaves test 24 boxXRLLLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLRRRR : acceptedLeaves test 24 boxXRLLLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXRLLLLLL : acceptedLeaves test 25 boxXRLLLLLL = some 16 := by
  join_triangle_counts leavesXRLLLLLLL, leavesXRLLLLLLR

private theorem leavesXRLLLLLR : acceptedLeaves test 25 boxXRLLLLLR = some 16 := by
  join_triangle_counts leavesXRLLLLLRL, leavesXRLLLLLRR

private theorem leavesXRLLLLRL : acceptedLeaves test 25 boxXRLLLLRL = some 16 := by
  join_triangle_counts leavesXRLLLLRLL, leavesXRLLLLRLR

private theorem leavesXRLLLLRR : acceptedLeaves test 25 boxXRLLLLRR = some 16 := by
  join_triangle_counts leavesXRLLLLRRL, leavesXRLLLLRRR

private theorem leavesXRLLLRLL : acceptedLeaves test 25 boxXRLLLRLL = some 16 := by
  join_triangle_counts leavesXRLLLRLLL, leavesXRLLLRLLR

private theorem leavesXRLLLRLR : acceptedLeaves test 25 boxXRLLLRLR = some 16 := by
  join_triangle_counts leavesXRLLLRLRL, leavesXRLLLRLRR

private theorem leavesXRLLLRRL : acceptedLeaves test 25 boxXRLLLRRL = some 16 := by
  join_triangle_counts leavesXRLLLRRLL, leavesXRLLLRRLR

private theorem leavesXRLLLRRR : acceptedLeaves test 25 boxXRLLLRRR = some 16 := by
  join_triangle_counts leavesXRLLLRRRL, leavesXRLLLRRRR

private theorem leavesXRLLLLL : acceptedLeaves test 26 boxXRLLLLL = some 32 := by
  join_triangle_counts leavesXRLLLLLL, leavesXRLLLLLR

private theorem leavesXRLLLLR : acceptedLeaves test 26 boxXRLLLLR = some 32 := by
  join_triangle_counts leavesXRLLLLRL, leavesXRLLLLRR

private theorem leavesXRLLLRL : acceptedLeaves test 26 boxXRLLLRL = some 32 := by
  join_triangle_counts leavesXRLLLRLL, leavesXRLLLRLR

private theorem leavesXRLLLRR : acceptedLeaves test 26 boxXRLLLRR = some 32 := by
  join_triangle_counts leavesXRLLLRRL, leavesXRLLLRRR

private theorem leavesXRLLLL : acceptedLeaves test 27 boxXRLLLL = some 64 := by
  join_triangle_counts leavesXRLLLLL, leavesXRLLLLR

private theorem leavesXRLLLR : acceptedLeaves test 27 boxXRLLLR = some 64 := by
  join_triangle_counts leavesXRLLLRL, leavesXRLLLRR

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 128 := by
  join_triangle_counts leavesXRLLLL, leavesXRLLLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩] = some 128 :=
  leavesXRLLL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayRightLeftLeftLeft
