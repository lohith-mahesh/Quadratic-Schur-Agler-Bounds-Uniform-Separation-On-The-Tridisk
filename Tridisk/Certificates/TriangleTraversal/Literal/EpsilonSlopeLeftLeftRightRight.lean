import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftRightRight
private def test : Test := .epsilonSlope
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLRR : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRRL : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLRRLL : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 250138895318⟩, ⟨0, 0⟩]
private def boxXLLRRLLL : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 240518168575⟩, ⟨0, 0⟩]
private def boxXLLRRLLLL : Box 3 := ![⟨0, 0⟩, ⟨230897441832, 235707805203⟩, ⟨0, 0⟩]
private def boxXLLRRLLLR : Box 3 := ![⟨0, 0⟩, ⟨235707805203, 240518168575⟩, ⟨0, 0⟩]
private def boxXLLRRLLR : Box 3 := ![⟨0, 0⟩, ⟨240518168575, 250138895318⟩, ⟨0, 0⟩]
private def boxXLLRRLLRL : Box 3 := ![⟨0, 0⟩, ⟨240518168575, 245328531946⟩, ⟨0, 0⟩]
private def boxXLLRRLLRR : Box 3 := ![⟨0, 0⟩, ⟨245328531946, 250138895318⟩, ⟨0, 0⟩]
private def boxXLLRRLR : Box 3 := ![⟨0, 0⟩, ⟨250138895318, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLRRLRL : Box 3 := ![⟨0, 0⟩, ⟨250138895318, 259759622061⟩, ⟨0, 0⟩]
private def boxXLLRRLRLL : Box 3 := ![⟨0, 0⟩, ⟨250138895318, 254949258689⟩, ⟨0, 0⟩]
private def boxXLLRRLRLR : Box 3 := ![⟨0, 0⟩, ⟨254949258689, 259759622061⟩, ⟨0, 0⟩]
private def boxXLLRRLRR : Box 3 := ![⟨0, 0⟩, ⟨259759622061, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLRRLRRL : Box 3 := ![⟨0, 0⟩, ⟨259759622061, 264569985432⟩, ⟨0, 0⟩]
private def boxXLLRRLRRR : Box 3 := ![⟨0, 0⟩, ⟨264569985432, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLRRR : Box 3 := ![⟨0, 0⟩, ⟨269380348804, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRRRL : Box 3 := ![⟨0, 0⟩, ⟨269380348804, 288621802290⟩, ⟨0, 0⟩]
private def boxXLLRRRLL : Box 3 := ![⟨0, 0⟩, ⟨269380348804, 279001075547⟩, ⟨0, 0⟩]
private def boxXLLRRRLLL : Box 3 := ![⟨0, 0⟩, ⟨269380348804, 274190712175⟩, ⟨0, 0⟩]
private def boxXLLRRRLLR : Box 3 := ![⟨0, 0⟩, ⟨274190712175, 279001075547⟩, ⟨0, 0⟩]
private def boxXLLRRRLR : Box 3 := ![⟨0, 0⟩, ⟨279001075547, 288621802290⟩, ⟨0, 0⟩]
private def boxXLLRRRLRL : Box 3 := ![⟨0, 0⟩, ⟨279001075547, 283811438918⟩, ⟨0, 0⟩]
private def boxXLLRRRLRR : Box 3 := ![⟨0, 0⟩, ⟨283811438918, 288621802290⟩, ⟨0, 0⟩]
private def boxXLLRRRR : Box 3 := ![⟨0, 0⟩, ⟨288621802290, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRRRRL : Box 3 := ![⟨0, 0⟩, ⟨288621802290, 298242529033⟩, ⟨0, 0⟩]
private def boxXLLRRRRLL : Box 3 := ![⟨0, 0⟩, ⟨288621802290, 293432165661⟩, ⟨0, 0⟩]
private def boxXLLRRRRLR : Box 3 := ![⟨0, 0⟩, ⟨293432165661, 298242529033⟩, ⟨0, 0⟩]
private def boxXLLRRRRR : Box 3 := ![⟨0, 0⟩, ⟨298242529033, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLRRRRRL : Box 3 := ![⟨0, 0⟩, ⟨298242529033, 303052892405⟩, ⟨0, 0⟩]
private def boxXLLRRRRRR : Box 3 := ![⟨0, 0⟩, ⟨303052892405, 307863255777⟩, ⟨0, 0⟩]

private theorem leavesXLLRRLLLL : acceptedLeaves test 24 boxXLLRRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLLLR : acceptedLeaves test 24 boxXLLRRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLLRL : acceptedLeaves test 24 boxXLLRRLLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLLRR : acceptedLeaves test 24 boxXLLRRLLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLRLL : acceptedLeaves test 24 boxXLLRRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLRLR : acceptedLeaves test 24 boxXLLRRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLRRL : acceptedLeaves test 24 boxXLLRRLRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLRRR : acceptedLeaves test 24 boxXLLRRLRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRLLL : acceptedLeaves test 24 boxXLLRRRLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRLLR : acceptedLeaves test 24 boxXLLRRRLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRLRL : acceptedLeaves test 24 boxXLLRRRLRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRLRR : acceptedLeaves test 24 boxXLLRRRLRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRRLL : acceptedLeaves test 24 boxXLLRRRRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRRLR : acceptedLeaves test 24 boxXLLRRRRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRRRL : acceptedLeaves test 24 boxXLLRRRRRL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRRRRR : acceptedLeaves test 24 boxXLLRRRRRR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRRLLL : acceptedLeaves test 25 boxXLLRRLLL = some 16 := by
  join_triangle_counts leavesXLLRRLLLL, leavesXLLRRLLLR

private theorem leavesXLLRRLLR : acceptedLeaves test 25 boxXLLRRLLR = some 16 := by
  join_triangle_counts leavesXLLRRLLRL, leavesXLLRRLLRR

private theorem leavesXLLRRLRL : acceptedLeaves test 25 boxXLLRRLRL = some 16 := by
  join_triangle_counts leavesXLLRRLRLL, leavesXLLRRLRLR

private theorem leavesXLLRRLRR : acceptedLeaves test 25 boxXLLRRLRR = some 16 := by
  join_triangle_counts leavesXLLRRLRRL, leavesXLLRRLRRR

private theorem leavesXLLRRRLL : acceptedLeaves test 25 boxXLLRRRLL = some 16 := by
  join_triangle_counts leavesXLLRRRLLL, leavesXLLRRRLLR

private theorem leavesXLLRRRLR : acceptedLeaves test 25 boxXLLRRRLR = some 16 := by
  join_triangle_counts leavesXLLRRRLRL, leavesXLLRRRLRR

private theorem leavesXLLRRRRL : acceptedLeaves test 25 boxXLLRRRRL = some 16 := by
  join_triangle_counts leavesXLLRRRRLL, leavesXLLRRRRLR

private theorem leavesXLLRRRRR : acceptedLeaves test 25 boxXLLRRRRR = some 16 := by
  join_triangle_counts leavesXLLRRRRRL, leavesXLLRRRRRR

private theorem leavesXLLRRLL : acceptedLeaves test 26 boxXLLRRLL = some 32 := by
  join_triangle_counts leavesXLLRRLLL, leavesXLLRRLLR

private theorem leavesXLLRRLR : acceptedLeaves test 26 boxXLLRRLR = some 32 := by
  join_triangle_counts leavesXLLRRLRL, leavesXLLRRLRR

private theorem leavesXLLRRRL : acceptedLeaves test 26 boxXLLRRRL = some 32 := by
  join_triangle_counts leavesXLLRRRLL, leavesXLLRRRLR

private theorem leavesXLLRRRR : acceptedLeaves test 26 boxXLLRRRR = some 32 := by
  join_triangle_counts leavesXLLRRRRL, leavesXLLRRRRR

private theorem leavesXLLRRL : acceptedLeaves test 27 boxXLLRRL = some 64 := by
  join_triangle_counts leavesXLLRRLL, leavesXLLRRLR

private theorem leavesXLLRRR : acceptedLeaves test 27 boxXLLRRR = some 64 := by
  join_triangle_counts leavesXLLRRRL, leavesXLLRRRR

private theorem leavesXLLRR : acceptedLeaves test 28 boxXLLRR = some 128 := by
  join_triangle_counts leavesXLLRRL, leavesXLLRRR

theorem count :
    acceptedLeaves .epsilonSlope 28 ![⟨0, 0⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩] = some 128 :=
  leavesXLLRR

end Tridisk.Certificates.TriangleDerivativeChecks.EpsilonSlopeReplayLeftLeftRightRight
