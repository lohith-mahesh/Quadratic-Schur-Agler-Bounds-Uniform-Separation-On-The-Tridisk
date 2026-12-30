import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftLeftRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLLR : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLRL : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLRLL : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 96207267430⟩, ⟨0, 0⟩]
private def boxXLLLRLLL : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 86586540687⟩, ⟨0, 0⟩]
private def boxXLLLRLLLL : Box 3 := ![⟨0, 0⟩, ⟨76965813944, 81776177315⟩, ⟨0, 0⟩]
private def boxXLLLRLLLR : Box 3 := ![⟨0, 0⟩, ⟨81776177315, 86586540687⟩, ⟨0, 0⟩]
private def boxXLLLRLLR : Box 3 := ![⟨0, 0⟩, ⟨86586540687, 96207267430⟩, ⟨0, 0⟩]
private def boxXLLLRLLRL : Box 3 := ![⟨0, 0⟩, ⟨86586540687, 91396904058⟩, ⟨0, 0⟩]
private def boxXLLLRLLRR : Box 3 := ![⟨0, 0⟩, ⟨91396904058, 96207267430⟩, ⟨0, 0⟩]
private def boxXLLLRLR : Box 3 := ![⟨0, 0⟩, ⟨96207267430, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLRLRL : Box 3 := ![⟨0, 0⟩, ⟨96207267430, 105827994173⟩, ⟨0, 0⟩]
private def boxXLLLRLRLL : Box 3 := ![⟨0, 0⟩, ⟨96207267430, 101017630801⟩, ⟨0, 0⟩]
private def boxXLLLRLRLR : Box 3 := ![⟨0, 0⟩, ⟨101017630801, 105827994173⟩, ⟨0, 0⟩]
private def boxXLLLRLRR : Box 3 := ![⟨0, 0⟩, ⟨105827994173, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLRLRRL : Box 3 := ![⟨0, 0⟩, ⟨105827994173, 110638357544⟩, ⟨0, 0⟩]
private def boxXLLLRLRRR : Box 3 := ![⟨0, 0⟩, ⟨110638357544, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLRR : Box 3 := ![⟨0, 0⟩, ⟨115448720916, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLRRL : Box 3 := ![⟨0, 0⟩, ⟨115448720916, 134690174402⟩, ⟨0, 0⟩]
private def boxXLLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨115448720916, 125069447659⟩, ⟨0, 0⟩]
private def boxXLLLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨115448720916, 120259084287⟩, ⟨0, 0⟩]
private def boxXLLLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨120259084287, 125069447659⟩, ⟨0, 0⟩]
private def boxXLLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨125069447659, 134690174402⟩, ⟨0, 0⟩]
private def boxXLLLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨125069447659, 129879811030⟩, ⟨0, 0⟩]
private def boxXLLLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨129879811030, 134690174402⟩, ⟨0, 0⟩]
private def boxXLLLRRR : Box 3 := ![⟨0, 0⟩, ⟨134690174402, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨134690174402, 144310901145⟩, ⟨0, 0⟩]
private def boxXLLLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨134690174402, 139500537773⟩, ⟨0, 0⟩]
private def boxXLLLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨139500537773, 144310901145⟩, ⟨0, 0⟩]
private def boxXLLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨144310901145, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨144310901145, 149121264516⟩, ⟨0, 0⟩]
private def boxXLLLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨149121264516, 153931627888⟩, ⟨0, 0⟩]

private theorem leavesXLLLRLLLL : acceptedLeaves test 24 boxXLLLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLLLR : acceptedLeaves test 24 boxXLLLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLLRL : acceptedLeaves test 24 boxXLLLRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLLRR : acceptedLeaves test 24 boxXLLLRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLRLL : acceptedLeaves test 24 boxXLLLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLRLR : acceptedLeaves test 24 boxXLLLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLRRL : acceptedLeaves test 24 boxXLLLRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLRRR : acceptedLeaves test 24 boxXLLLRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRLLL : acceptedLeaves test 24 boxXLLLRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRLLR : acceptedLeaves test 24 boxXLLLRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRLRL : acceptedLeaves test 24 boxXLLLRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRLRR : acceptedLeaves test 24 boxXLLLRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRRLL : acceptedLeaves test 24 boxXLLLRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRRLR : acceptedLeaves test 24 boxXLLLRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRRRL : acceptedLeaves test 24 boxXLLLRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRRRRR : acceptedLeaves test 24 boxXLLLRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLRLLL : acceptedLeaves test 25 boxXLLLRLLL = some 16 := by
  join_triangle_counts leavesXLLLRLLLL, leavesXLLLRLLLR

private theorem leavesXLLLRLLR : acceptedLeaves test 25 boxXLLLRLLR = some 16 := by
  join_triangle_counts leavesXLLLRLLRL, leavesXLLLRLLRR

private theorem leavesXLLLRLRL : acceptedLeaves test 25 boxXLLLRLRL = some 16 := by
  join_triangle_counts leavesXLLLRLRLL, leavesXLLLRLRLR

private theorem leavesXLLLRLRR : acceptedLeaves test 25 boxXLLLRLRR = some 16 := by
  join_triangle_counts leavesXLLLRLRRL, leavesXLLLRLRRR

private theorem leavesXLLLRRLL : acceptedLeaves test 25 boxXLLLRRLL = some 16 := by
  join_triangle_counts leavesXLLLRRLLL, leavesXLLLRRLLR

private theorem leavesXLLLRRLR : acceptedLeaves test 25 boxXLLLRRLR = some 16 := by
  join_triangle_counts leavesXLLLRRLRL, leavesXLLLRRLRR

private theorem leavesXLLLRRRL : acceptedLeaves test 25 boxXLLLRRRL = some 16 := by
  join_triangle_counts leavesXLLLRRRLL, leavesXLLLRRRLR

private theorem leavesXLLLRRRR : acceptedLeaves test 25 boxXLLLRRRR = some 16 := by
  join_triangle_counts leavesXLLLRRRRL, leavesXLLLRRRRR

private theorem leavesXLLLRLL : acceptedLeaves test 26 boxXLLLRLL = some 32 := by
  join_triangle_counts leavesXLLLRLLL, leavesXLLLRLLR

private theorem leavesXLLLRLR : acceptedLeaves test 26 boxXLLLRLR = some 32 := by
  join_triangle_counts leavesXLLLRLRL, leavesXLLLRLRR

private theorem leavesXLLLRRL : acceptedLeaves test 26 boxXLLLRRL = some 32 := by
  join_triangle_counts leavesXLLLRRLL, leavesXLLLRRLR

private theorem leavesXLLLRRR : acceptedLeaves test 26 boxXLLLRRR = some 32 := by
  join_triangle_counts leavesXLLLRRRL, leavesXLLLRRRR

private theorem leavesXLLLRL : acceptedLeaves test 27 boxXLLLRL = some 64 := by
  join_triangle_counts leavesXLLLRLL, leavesXLLLRLR

private theorem leavesXLLLRR : acceptedLeaves test 27 boxXLLLRR = some 64 := by
  join_triangle_counts leavesXLLLRRL, leavesXLLLRRR

private theorem leavesXLLLR : acceptedLeaves test 28 boxXLLLR = some 128 := by
  join_triangle_counts leavesXLLLRL, leavesXLLLRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLLLR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftLeftRight
