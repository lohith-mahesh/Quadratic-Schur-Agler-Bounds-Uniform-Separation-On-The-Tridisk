import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftRightLeft
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLRL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨923589767332, 962072674304⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨923589767332, 962072674304⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨923589767332, 942831220818⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨942831220818, 962072674304⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨923589767332, 962072674304⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨962072674304, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨962072674304, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨962072674304, 981314127790⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨981314127790, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨962072674304, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1000555581276, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1000555581276, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1000555581276, 1019797034762⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1019797034762, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1000555581276, 1039038488248⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1039038488248, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1039038488248, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1039038488248, 1058279941734⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1058279941734, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1039038488248, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨923589767332, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLLRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨923589767332, 1000555581276⟩, ⟨0, 0⟩]
private def boxXRLRLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨1000555581276, 1077521395221⟩, ⟨0, 0⟩]
private def boxXRLRLR : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1077521395221, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1077521395221, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1077521395221, 1096762848707⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1096762848707, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1077521395221, 1116004302193⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1116004302193, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1116004302193, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1116004302193, 1135245755679⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1135245755679, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1116004302193, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1154487209165, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1154487209165, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1154487209165, 1173728662651⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1173728662651, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1154487209165, 1192970116137⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨1192970116137, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1192970116137, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1192970116137, 1212211569623⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨1212211569623, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨1192970116137, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨1077521395221, 1231453023110⟩, ⟨0, 0⟩]
private def boxXRLRLRRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨1077521395221, 1154487209165⟩, ⟨0, 0⟩]
private def boxXRLRLRRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨1154487209165, 1231453023110⟩, ⟨0, 0⟩]

private theorem leavesXRLRLLLLLLLL : acceptedLeaves test 21 boxXRLRLLLLLLLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLLLR : acceptedLeaves test 21 boxXRLRLLLLLLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLRLL : acceptedLeaves test 21 boxXRLRLLLLLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLRLR : acceptedLeaves test 21 boxXRLRLLLLLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLLLL : acceptedLeaves test 21 boxXRLRLLLRLLLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLLLR : acceptedLeaves test 21 boxXRLRLLLRLLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLRLL : acceptedLeaves test 21 boxXRLRLLLRLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLRLR : acceptedLeaves test 21 boxXRLRLLLRLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLLLL : acceptedLeaves test 21 boxXRLRLRLLLLLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLLLR : acceptedLeaves test 21 boxXRLRLRLLLLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLRLL : acceptedLeaves test 21 boxXRLRLRLLLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLRLR : acceptedLeaves test 21 boxXRLRLRLLLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLLLL : acceptedLeaves test 21 boxXRLRLRLRLLLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLLLR : acceptedLeaves test 21 boxXRLRLRLRLLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLRLL : acceptedLeaves test 21 boxXRLRLRLRLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLRLR : acceptedLeaves test 21 boxXRLRLRLRLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLLL : acceptedLeaves test 22 boxXRLRLLLLLLL = some 10 := by
  join_triangle_counts leavesXRLRLLLLLLLL, leavesXRLRLLLLLLLR

private theorem leavesXRLRLLLLLLR : acceptedLeaves test 22 boxXRLRLLLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLRL : acceptedLeaves test 22 boxXRLRLLLLLRL = some 10 := by
  join_triangle_counts leavesXRLRLLLLLRLL, leavesXRLRLLLLLRLR

private theorem leavesXRLRLLLLLRR : acceptedLeaves test 22 boxXRLRLLLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLLL : acceptedLeaves test 22 boxXRLRLLLRLLL = some 10 := by
  join_triangle_counts leavesXRLRLLLRLLLL, leavesXRLRLLLRLLLR

private theorem leavesXRLRLLLRLLR : acceptedLeaves test 22 boxXRLRLLLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRLRL : acceptedLeaves test 22 boxXRLRLLLRLRL = some 10 := by
  join_triangle_counts leavesXRLRLLLRLRLL, leavesXRLRLLLRLRLR

private theorem leavesXRLRLLLRLRR : acceptedLeaves test 22 boxXRLRLLLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLLL : acceptedLeaves test 22 boxXRLRLRLLLLL = some 10 := by
  join_triangle_counts leavesXRLRLRLLLLLL, leavesXRLRLRLLLLLR

private theorem leavesXRLRLRLLLLR : acceptedLeaves test 22 boxXRLRLRLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLLRL : acceptedLeaves test 22 boxXRLRLRLLLRL = some 10 := by
  join_triangle_counts leavesXRLRLRLLLRLL, leavesXRLRLRLLLRLR

private theorem leavesXRLRLRLLLRR : acceptedLeaves test 22 boxXRLRLRLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLLL : acceptedLeaves test 22 boxXRLRLRLRLLL = some 10 := by
  join_triangle_counts leavesXRLRLRLRLLLL, leavesXRLRLRLRLLLR

private theorem leavesXRLRLRLRLLR : acceptedLeaves test 22 boxXRLRLRLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRLRL : acceptedLeaves test 22 boxXRLRLRLRLRL = some 10 := by
  join_triangle_counts leavesXRLRLRLRLRLL, leavesXRLRLRLRLRLR

private theorem leavesXRLRLRLRLRR : acceptedLeaves test 22 boxXRLRLRLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLLLL : acceptedLeaves test 23 boxXRLRLLLLLL = some 14 := by
  join_triangle_counts leavesXRLRLLLLLLL, leavesXRLRLLLLLLR

private theorem leavesXRLRLLLLLR : acceptedLeaves test 23 boxXRLRLLLLLR = some 14 := by
  join_triangle_counts leavesXRLRLLLLLRL, leavesXRLRLLLLLRR

private theorem leavesXRLRLLLRLL : acceptedLeaves test 23 boxXRLRLLLRLL = some 14 := by
  join_triangle_counts leavesXRLRLLLRLLL, leavesXRLRLLLRLLR

private theorem leavesXRLRLLLRLR : acceptedLeaves test 23 boxXRLRLLLRLR = some 14 := by
  join_triangle_counts leavesXRLRLLLRLRL, leavesXRLRLLLRLRR

private theorem leavesXRLRLRLLLL : acceptedLeaves test 23 boxXRLRLRLLLL = some 14 := by
  join_triangle_counts leavesXRLRLRLLLLL, leavesXRLRLRLLLLR

private theorem leavesXRLRLRLLLR : acceptedLeaves test 23 boxXRLRLRLLLR = some 14 := by
  join_triangle_counts leavesXRLRLRLLLRL, leavesXRLRLRLLLRR

private theorem leavesXRLRLRLRLL : acceptedLeaves test 23 boxXRLRLRLRLL = some 14 := by
  join_triangle_counts leavesXRLRLRLRLLL, leavesXRLRLRLRLLR

private theorem leavesXRLRLRLRLR : acceptedLeaves test 23 boxXRLRLRLRLR = some 14 := by
  join_triangle_counts leavesXRLRLRLRLRL, leavesXRLRLRLRLRR

private theorem leavesXRLRLLLLL : acceptedLeaves test 24 boxXRLRLLLLL = some 28 := by
  join_triangle_counts leavesXRLRLLLLLL, leavesXRLRLLLLLR

private theorem leavesXRLRLLLLR : acceptedLeaves test 24 boxXRLRLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLRL : acceptedLeaves test 24 boxXRLRLLLRL = some 28 := by
  join_triangle_counts leavesXRLRLLLRLL, leavesXRLRLLLRLR

private theorem leavesXRLRLLLRR : acceptedLeaves test 24 boxXRLRLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLLL : acceptedLeaves test 24 boxXRLRLRLLL = some 28 := by
  join_triangle_counts leavesXRLRLRLLLL, leavesXRLRLRLLLR

private theorem leavesXRLRLRLLR : acceptedLeaves test 24 boxXRLRLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLRLRL : acceptedLeaves test 24 boxXRLRLRLRL = some 28 := by
  join_triangle_counts leavesXRLRLRLRLL, leavesXRLRLRLRLR

private theorem leavesXRLRLRLRR : acceptedLeaves test 24 boxXRLRLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLRLLLL : acceptedLeaves test 25 boxXRLRLLLL = some 32 := by
  join_triangle_counts leavesXRLRLLLLL, leavesXRLRLLLLR

private theorem leavesXRLRLLLR : acceptedLeaves test 25 boxXRLRLLLR = some 32 := by
  join_triangle_counts leavesXRLRLLLRL, leavesXRLRLLLRR

private theorem leavesXRLRLLRL : acceptedLeaves test 25 boxXRLRLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLRR : acceptedLeaves test 25 boxXRLRLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRLL : acceptedLeaves test 25 boxXRLRLRLL = some 32 := by
  join_triangle_counts leavesXRLRLRLLL, leavesXRLRLRLLR

private theorem leavesXRLRLRLR : acceptedLeaves test 25 boxXRLRLRLR = some 32 := by
  join_triangle_counts leavesXRLRLRLRL, leavesXRLRLRLRR

private theorem leavesXRLRLRRL : acceptedLeaves test 25 boxXRLRLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLRRR : acceptedLeaves test 25 boxXRLRLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLRLLL : acceptedLeaves test 26 boxXRLRLLL = some 64 := by
  join_triangle_counts leavesXRLRLLLL, leavesXRLRLLLR

private theorem leavesXRLRLLR : acceptedLeaves test 26 boxXRLRLLR = some 10 := by
  join_triangle_counts leavesXRLRLLRL, leavesXRLRLLRR

private theorem leavesXRLRLRL : acceptedLeaves test 26 boxXRLRLRL = some 64 := by
  join_triangle_counts leavesXRLRLRLL, leavesXRLRLRLR

private theorem leavesXRLRLRR : acceptedLeaves test 26 boxXRLRLRR = some 10 := by
  join_triangle_counts leavesXRLRLRRL, leavesXRLRLRRR

private theorem leavesXRLRLL : acceptedLeaves test 27 boxXRLRLL = some 74 := by
  join_triangle_counts leavesXRLRLLL, leavesXRLRLLR

private theorem leavesXRLRLR : acceptedLeaves test 27 boxXRLRLR = some 74 := by
  join_triangle_counts leavesXRLRLRL, leavesXRLRLRR

private theorem leavesXRLRL : acceptedLeaves test 28 boxXRLRL = some 148 := by
  join_triangle_counts leavesXRLRLL, leavesXRLRLR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-422212465066), (-263882790667)⟩, ⟨923589767332, 1231453023110⟩, ⟨0, 0⟩] = some 148 :=
  leavesXRLRL

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftRightLeft
