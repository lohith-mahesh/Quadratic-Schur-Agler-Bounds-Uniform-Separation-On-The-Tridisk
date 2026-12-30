import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftLeftLeft
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 19241453486⟩, ⟨0, 0⟩]
private def boxXLLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 9620726743⟩, ⟨0, 0⟩]
private def boxXLLLLLLLL : Box 3 := ![⟨0, 0⟩, ⟨0, 4810363371⟩, ⟨0, 0⟩]
private def boxXLLLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨4810363371, 9620726743⟩, ⟨0, 0⟩]
private def boxXLLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨9620726743, 19241453486⟩, ⟨0, 0⟩]
private def boxXLLLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨9620726743, 14431090114⟩, ⟨0, 0⟩]
private def boxXLLLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨14431090114, 19241453486⟩, ⟨0, 0⟩]
private def boxXLLLLLR : Box 3 := ![⟨0, 0⟩, ⟨19241453486, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨19241453486, 28862180229⟩, ⟨0, 0⟩]
private def boxXLLLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨19241453486, 24051816857⟩, ⟨0, 0⟩]
private def boxXLLLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨24051816857, 28862180229⟩, ⟨0, 0⟩]
private def boxXLLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨28862180229, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨28862180229, 33672543600⟩, ⟨0, 0⟩]
private def boxXLLLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨33672543600, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLR : Box 3 := ![⟨0, 0⟩, ⟨38482906972, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLRL : Box 3 := ![⟨0, 0⟩, ⟨38482906972, 57724360458⟩, ⟨0, 0⟩]
private def boxXLLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨38482906972, 48103633715⟩, ⟨0, 0⟩]
private def boxXLLLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨38482906972, 43293270343⟩, ⟨0, 0⟩]
private def boxXLLLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨43293270343, 48103633715⟩, ⟨0, 0⟩]
private def boxXLLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨48103633715, 57724360458⟩, ⟨0, 0⟩]
private def boxXLLLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨48103633715, 52913997086⟩, ⟨0, 0⟩]
private def boxXLLLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨52913997086, 57724360458⟩, ⟨0, 0⟩]
private def boxXLLLLRR : Box 3 := ![⟨0, 0⟩, ⟨57724360458, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨57724360458, 67345087201⟩, ⟨0, 0⟩]
private def boxXLLLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨57724360458, 62534723829⟩, ⟨0, 0⟩]
private def boxXLLLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨62534723829, 67345087201⟩, ⟨0, 0⟩]
private def boxXLLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨67345087201, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨67345087201, 72155450572⟩, ⟨0, 0⟩]
private def boxXLLLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨72155450572, 76965813944⟩, ⟨0, 0⟩]

private theorem leavesXLLLLLLLL : acceptedLeaves test 24 boxXLLLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLR : acceptedLeaves test 24 boxXLLLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRL : acceptedLeaves test 24 boxXLLLLLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRR : acceptedLeaves test 24 boxXLLLLLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLRLL : acceptedLeaves test 24 boxXLLLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLRLR : acceptedLeaves test 24 boxXLLLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLRRL : acceptedLeaves test 24 boxXLLLLLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLRRR : acceptedLeaves test 24 boxXLLLLLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLL : acceptedLeaves test 24 boxXLLLLRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLR : acceptedLeaves test 24 boxXLLLLRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRL : acceptedLeaves test 24 boxXLLLLRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRR : acceptedLeaves test 24 boxXLLLLRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRRLL : acceptedLeaves test 24 boxXLLLLRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRRLR : acceptedLeaves test 24 boxXLLLLRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRRRL : acceptedLeaves test 24 boxXLLLLRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRRRR : acceptedLeaves test 24 boxXLLLLRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLL : acceptedLeaves test 25 boxXLLLLLLL = some 16 := by
  join_triangle_counts leavesXLLLLLLLL, leavesXLLLLLLLR

private theorem leavesXLLLLLLR : acceptedLeaves test 25 boxXLLLLLLR = some 16 := by
  join_triangle_counts leavesXLLLLLLRL, leavesXLLLLLLRR

private theorem leavesXLLLLLRL : acceptedLeaves test 25 boxXLLLLLRL = some 16 := by
  join_triangle_counts leavesXLLLLLRLL, leavesXLLLLLRLR

private theorem leavesXLLLLLRR : acceptedLeaves test 25 boxXLLLLLRR = some 16 := by
  join_triangle_counts leavesXLLLLLRRL, leavesXLLLLLRRR

private theorem leavesXLLLLRLL : acceptedLeaves test 25 boxXLLLLRLL = some 16 := by
  join_triangle_counts leavesXLLLLRLLL, leavesXLLLLRLLR

private theorem leavesXLLLLRLR : acceptedLeaves test 25 boxXLLLLRLR = some 16 := by
  join_triangle_counts leavesXLLLLRLRL, leavesXLLLLRLRR

private theorem leavesXLLLLRRL : acceptedLeaves test 25 boxXLLLLRRL = some 16 := by
  join_triangle_counts leavesXLLLLRRLL, leavesXLLLLRRLR

private theorem leavesXLLLLRRR : acceptedLeaves test 25 boxXLLLLRRR = some 16 := by
  join_triangle_counts leavesXLLLLRRRL, leavesXLLLLRRRR

private theorem leavesXLLLLLL : acceptedLeaves test 26 boxXLLLLLL = some 32 := by
  join_triangle_counts leavesXLLLLLLL, leavesXLLLLLLR

private theorem leavesXLLLLLR : acceptedLeaves test 26 boxXLLLLLR = some 32 := by
  join_triangle_counts leavesXLLLLLRL, leavesXLLLLLRR

private theorem leavesXLLLLRL : acceptedLeaves test 26 boxXLLLLRL = some 32 := by
  join_triangle_counts leavesXLLLLRLL, leavesXLLLLRLR

private theorem leavesXLLLLRR : acceptedLeaves test 26 boxXLLLLRR = some 32 := by
  join_triangle_counts leavesXLLLLRRL, leavesXLLLLRRR

private theorem leavesXLLLLL : acceptedLeaves test 27 boxXLLLLL = some 64 := by
  join_triangle_counts leavesXLLLLLL, leavesXLLLLLR

private theorem leavesXLLLLR : acceptedLeaves test 27 boxXLLLLR = some 64 := by
  join_triangle_counts leavesXLLLLRL, leavesXLLLLRR

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 128 := by
  join_triangle_counts leavesXLLLLL, leavesXLLLLR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLLLL

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftLeftLeft
