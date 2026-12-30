import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftLeftLeft
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXRLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨615726511555, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨615726511555, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨615726511555, 634967965041⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨634967965041, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨615726511555, 654209418527⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨654209418527, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨654209418527, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨654209418527, 673450872013⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨673450872013, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨654209418527, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨692692325499, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨692692325499, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨692692325499, 711933778985⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨711933778985, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨692692325499, 731175232471⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨731175232471, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨731175232471, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨731175232471, 750416685957⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨750416685957, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨731175232471, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨615726511555, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLLRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨615726511555, 692692325499⟩, ⟨0, 0⟩]
private def boxXRLLLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨692692325499, 769658139443⟩, ⟨0, 0⟩]
private def boxXRLLLR : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨769658139443, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨769658139443, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨769658139443, 788899592929⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨788899592929, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨769658139443, 808141046415⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨808141046415, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨808141046415, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨808141046415, 827382499901⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨827382499901, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨808141046415, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨846623953387, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨846623953387, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨846623953387, 865865406873⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨865865406873, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨846623953387, 885106860359⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨885106860359, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨885106860359, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨885106860359, 904348313845⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨904348313845, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨885106860359, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨769658139443, 923589767332⟩, ⟨0, 0⟩]
private def boxXRLLLRRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨769658139443, 846623953387⟩, ⟨0, 0⟩]
private def boxXRLLLRRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨846623953387, 923589767332⟩, ⟨0, 0⟩]

private theorem leavesXRLLLLLLLLLL : acceptedLeaves test 21 boxXRLLLLLLLLLL = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLLLR : acceptedLeaves test 21 boxXRLLLLLLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLRLL : acceptedLeaves test 21 boxXRLLLLLLLRLL = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLRLR : acceptedLeaves test 21 boxXRLLLLLLLRLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLLLL : acceptedLeaves test 21 boxXRLLLLLRLLLL = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLLLR : acceptedLeaves test 21 boxXRLLLLLRLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLRLL : acceptedLeaves test 21 boxXRLLLLLRLRLL = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLRLR : acceptedLeaves test 21 boxXRLLLLLRLRLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLLLL : acceptedLeaves test 21 boxXRLLLRLLLLLL = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLLLR : acceptedLeaves test 21 boxXRLLLRLLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLRLL : acceptedLeaves test 21 boxXRLLLRLLLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLRLR : acceptedLeaves test 21 boxXRLLLRLLLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLLLL : acceptedLeaves test 21 boxXRLLLRLRLLLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLLLR : acceptedLeaves test 21 boxXRLLLRLRLLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLRLL : acceptedLeaves test 21 boxXRLLLRLRLRLL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLRLR : acceptedLeaves test 21 boxXRLLLRLRLRLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLLL : acceptedLeaves test 22 boxXRLLLLLLLLL = some 12 := by
  join_triangle_counts leavesXRLLLLLLLLLL, leavesXRLLLLLLLLLR

private theorem leavesXRLLLLLLLLR : acceptedLeaves test 22 boxXRLLLLLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLRL : acceptedLeaves test 22 boxXRLLLLLLLRL = some 12 := by
  join_triangle_counts leavesXRLLLLLLLRLL, leavesXRLLLLLLLRLR

private theorem leavesXRLLLLLLLRR : acceptedLeaves test 22 boxXRLLLLLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLLL : acceptedLeaves test 22 boxXRLLLLLRLLL = some 12 := by
  join_triangle_counts leavesXRLLLLLRLLLL, leavesXRLLLLLRLLLR

private theorem leavesXRLLLLLRLLR : acceptedLeaves test 22 boxXRLLLLLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRLRL : acceptedLeaves test 22 boxXRLLLLLRLRL = some 12 := by
  join_triangle_counts leavesXRLLLLLRLRLL, leavesXRLLLLLRLRLR

private theorem leavesXRLLLLLRLRR : acceptedLeaves test 22 boxXRLLLLLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLLL : acceptedLeaves test 22 boxXRLLLRLLLLL = some 12 := by
  join_triangle_counts leavesXRLLLRLLLLLL, leavesXRLLLRLLLLLR

private theorem leavesXRLLLRLLLLR : acceptedLeaves test 22 boxXRLLLRLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLLRL : acceptedLeaves test 22 boxXRLLLRLLLRL = some 10 := by
  join_triangle_counts leavesXRLLLRLLLRLL, leavesXRLLLRLLLRLR

private theorem leavesXRLLLRLLLRR : acceptedLeaves test 22 boxXRLLLRLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLLL : acceptedLeaves test 22 boxXRLLLRLRLLL = some 10 := by
  join_triangle_counts leavesXRLLLRLRLLLL, leavesXRLLLRLRLLLR

private theorem leavesXRLLLRLRLLR : acceptedLeaves test 22 boxXRLLLRLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRLRL : acceptedLeaves test 22 boxXRLLLRLRLRL = some 10 := by
  join_triangle_counts leavesXRLLLRLRLRLL, leavesXRLLLRLRLRLR

private theorem leavesXRLLLRLRLRR : acceptedLeaves test 22 boxXRLLLRLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLLLLLL : acceptedLeaves test 23 boxXRLLLLLLLL = some 16 := by
  join_triangle_counts leavesXRLLLLLLLLL, leavesXRLLLLLLLLR

private theorem leavesXRLLLLLLLR : acceptedLeaves test 23 boxXRLLLLLLLR = some 16 := by
  join_triangle_counts leavesXRLLLLLLLRL, leavesXRLLLLLLLRR

private theorem leavesXRLLLLLRLL : acceptedLeaves test 23 boxXRLLLLLRLL = some 16 := by
  join_triangle_counts leavesXRLLLLLRLLL, leavesXRLLLLLRLLR

private theorem leavesXRLLLLLRLR : acceptedLeaves test 23 boxXRLLLLLRLR = some 16 := by
  join_triangle_counts leavesXRLLLLLRLRL, leavesXRLLLLLRLRR

private theorem leavesXRLLLRLLLL : acceptedLeaves test 23 boxXRLLLRLLLL = some 16 := by
  join_triangle_counts leavesXRLLLRLLLLL, leavesXRLLLRLLLLR

private theorem leavesXRLLLRLLLR : acceptedLeaves test 23 boxXRLLLRLLLR = some 14 := by
  join_triangle_counts leavesXRLLLRLLLRL, leavesXRLLLRLLLRR

private theorem leavesXRLLLRLRLL : acceptedLeaves test 23 boxXRLLLRLRLL = some 14 := by
  join_triangle_counts leavesXRLLLRLRLLL, leavesXRLLLRLRLLR

private theorem leavesXRLLLRLRLR : acceptedLeaves test 23 boxXRLLLRLRLR = some 14 := by
  join_triangle_counts leavesXRLLLRLRLRL, leavesXRLLLRLRLRR

private theorem leavesXRLLLLLLL : acceptedLeaves test 24 boxXRLLLLLLL = some 32 := by
  join_triangle_counts leavesXRLLLLLLLL, leavesXRLLLLLLLR

private theorem leavesXRLLLLLLR : acceptedLeaves test 24 boxXRLLLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLLLRL : acceptedLeaves test 24 boxXRLLLLLRL = some 32 := by
  join_triangle_counts leavesXRLLLLLRLL, leavesXRLLLLLRLR

private theorem leavesXRLLLLLRR : acceptedLeaves test 24 boxXRLLLLLRR = some 6 := by
  check_triangle_leaf

private theorem leavesXRLLLRLLL : acceptedLeaves test 24 boxXRLLLRLLL = some 30 := by
  join_triangle_counts leavesXRLLLRLLLL, leavesXRLLLRLLLR

private theorem leavesXRLLLRLLR : acceptedLeaves test 24 boxXRLLLRLLR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLRL : acceptedLeaves test 24 boxXRLLLRLRL = some 28 := by
  join_triangle_counts leavesXRLLLRLRLL, leavesXRLLLRLRLR

private theorem leavesXRLLLRLRR : acceptedLeaves test 24 boxXRLLLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXRLLLLLL : acceptedLeaves test 25 boxXRLLLLLL = some 38 := by
  join_triangle_counts leavesXRLLLLLLL, leavesXRLLLLLLR

private theorem leavesXRLLLLLR : acceptedLeaves test 25 boxXRLLLLLR = some 38 := by
  join_triangle_counts leavesXRLLLLLRL, leavesXRLLLLLRR

private theorem leavesXRLLLLRL : acceptedLeaves test 25 boxXRLLLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLLRR : acceptedLeaves test 25 boxXRLLLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRLL : acceptedLeaves test 25 boxXRLLLRLL = some 35 := by
  join_triangle_counts leavesXRLLLRLLL, leavesXRLLLRLLR

private theorem leavesXRLLLRLR : acceptedLeaves test 25 boxXRLLLRLR = some 32 := by
  join_triangle_counts leavesXRLLLRLRL, leavesXRLLLRLRR

private theorem leavesXRLLLRRL : acceptedLeaves test 25 boxXRLLLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLRRR : acceptedLeaves test 25 boxXRLLLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXRLLLLL : acceptedLeaves test 26 boxXRLLLLL = some 76 := by
  join_triangle_counts leavesXRLLLLLL, leavesXRLLLLLR

private theorem leavesXRLLLLR : acceptedLeaves test 26 boxXRLLLLR = some 10 := by
  join_triangle_counts leavesXRLLLLRL, leavesXRLLLLRR

private theorem leavesXRLLLRL : acceptedLeaves test 26 boxXRLLLRL = some 67 := by
  join_triangle_counts leavesXRLLLRLL, leavesXRLLLRLR

private theorem leavesXRLLLRR : acceptedLeaves test 26 boxXRLLLRR = some 10 := by
  join_triangle_counts leavesXRLLLRRL, leavesXRLLLRRR

private theorem leavesXRLLLL : acceptedLeaves test 27 boxXRLLLL = some 86 := by
  join_triangle_counts leavesXRLLLLL, leavesXRLLLLR

private theorem leavesXRLLLR : acceptedLeaves test 27 boxXRLLLR = some 77 := by
  join_triangle_counts leavesXRLLLRL, leavesXRLLLRR

private theorem leavesXRLLL : acceptedLeaves test 28 boxXRLLL = some 163 := by
  join_triangle_counts leavesXRLLLL, leavesXRLLLR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-422212465066), (-263882790667)⟩, ⟨615726511555, 923589767332⟩, ⟨0, 0⟩] = some 163 :=
  leavesXRLLL

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayRightLeftLeftLeft
