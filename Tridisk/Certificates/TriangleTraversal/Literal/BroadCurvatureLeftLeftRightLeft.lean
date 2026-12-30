import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftRightLeft
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLRL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨307863255777, 346346162749⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨307863255777, 346346162749⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨307863255777, 327104709263⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨327104709263, 346346162749⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨307863255777, 346346162749⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨346346162749, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨346346162749, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨346346162749, 365587616235⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨365587616235, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨346346162749, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨384829069721, 423311976693⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨384829069721, 423311976693⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨384829069721, 404070523207⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨404070523207, 423311976693⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨384829069721, 423311976693⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨423311976693, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨423311976693, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨423311976693, 442553430179⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨442553430179, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨423311976693, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨307863255777, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLLRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨307863255777, 384829069721⟩, ⟨0, 0⟩]
private def boxXLLRLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨384829069721, 461794883666⟩, ⟨0, 0⟩]
private def boxXLLRLR : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨461794883666, 500277790638⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨461794883666, 500277790638⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨461794883666, 481036337152⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨481036337152, 500277790638⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨461794883666, 500277790638⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨500277790638, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨500277790638, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨500277790638, 519519244124⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨519519244124, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨500277790638, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨538760697610, 577243604582⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨538760697610, 577243604582⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨538760697610, 558002151096⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨558002151096, 577243604582⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨538760697610, 577243604582⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨577243604582, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨577243604582, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨577243604582, 596485058068⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨596485058068, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨577243604582, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨461794883666, 615726511555⟩, ⟨0, 0⟩]
private def boxXLLRLRRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨461794883666, 538760697610⟩, ⟨0, 0⟩]
private def boxXLLRLRRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨538760697610, 615726511555⟩, ⟨0, 0⟩]

private theorem leavesXLLRLLLLLLLL : acceptedLeaves test 21 boxXLLRLLLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLLLR : acceptedLeaves test 21 boxXLLRLLLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLRLL : acceptedLeaves test 21 boxXLLRLLLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLRLR : acceptedLeaves test 21 boxXLLRLLLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLLLL : acceptedLeaves test 21 boxXLLRLLLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLLLR : acceptedLeaves test 21 boxXLLRLLLRLLLR = some 7 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLRLL : acceptedLeaves test 21 boxXLLRLLLRLRLL = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLRLR : acceptedLeaves test 21 boxXLLRLLLRLRLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLLLL : acceptedLeaves test 21 boxXLLRLRLLLLLL = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLLLR : acceptedLeaves test 21 boxXLLRLRLLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLRLL : acceptedLeaves test 21 boxXLLRLRLLLRLL = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLRLR : acceptedLeaves test 21 boxXLLRLRLLLRLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLLLL : acceptedLeaves test 21 boxXLLRLRLRLLLL = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLLLR : acceptedLeaves test 21 boxXLLRLRLRLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLRLL : acceptedLeaves test 21 boxXLLRLRLRLRLL = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLRLR : acceptedLeaves test 21 boxXLLRLRLRLRLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLLL : acceptedLeaves test 22 boxXLLRLLLLLLL = some 16 := by
  join_triangle_counts leavesXLLRLLLLLLLL, leavesXLLRLLLLLLLR

private theorem leavesXLLRLLLLLLR : acceptedLeaves test 22 boxXLLRLLLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLRL : acceptedLeaves test 22 boxXLLRLLLLLRL = some 16 := by
  join_triangle_counts leavesXLLRLLLLLRLL, leavesXLLRLLLLLRLR

private theorem leavesXLLRLLLLLRR : acceptedLeaves test 22 boxXLLRLLLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLLL : acceptedLeaves test 22 boxXLLRLLLRLLL = some 15 := by
  join_triangle_counts leavesXLLRLLLRLLLL, leavesXLLRLLLRLLLR

private theorem leavesXLLRLLLRLLR : acceptedLeaves test 22 boxXLLRLLLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRLRL : acceptedLeaves test 22 boxXLLRLLLRLRL = some 12 := by
  join_triangle_counts leavesXLLRLLLRLRLL, leavesXLLRLLLRLRLR

private theorem leavesXLLRLLLRLRR : acceptedLeaves test 22 boxXLLRLLLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLLL : acceptedLeaves test 22 boxXLLRLRLLLLL = some 12 := by
  join_triangle_counts leavesXLLRLRLLLLLL, leavesXLLRLRLLLLLR

private theorem leavesXLLRLRLLLLR : acceptedLeaves test 22 boxXLLRLRLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLLRL : acceptedLeaves test 22 boxXLLRLRLLLRL = some 12 := by
  join_triangle_counts leavesXLLRLRLLLRLL, leavesXLLRLRLLLRLR

private theorem leavesXLLRLRLLLRR : acceptedLeaves test 22 boxXLLRLRLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLLL : acceptedLeaves test 22 boxXLLRLRLRLLL = some 12 := by
  join_triangle_counts leavesXLLRLRLRLLLL, leavesXLLRLRLRLLLR

private theorem leavesXLLRLRLRLLR : acceptedLeaves test 22 boxXLLRLRLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRLRL : acceptedLeaves test 22 boxXLLRLRLRLRL = some 12 := by
  join_triangle_counts leavesXLLRLRLRLRLL, leavesXLLRLRLRLRLR

private theorem leavesXLLRLRLRLRR : acceptedLeaves test 22 boxXLLRLRLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLRLLLLLL : acceptedLeaves test 23 boxXLLRLLLLLL = some 20 := by
  join_triangle_counts leavesXLLRLLLLLLL, leavesXLLRLLLLLLR

private theorem leavesXLLRLLLLLR : acceptedLeaves test 23 boxXLLRLLLLLR = some 20 := by
  join_triangle_counts leavesXLLRLLLLLRL, leavesXLLRLLLLLRR

private theorem leavesXLLRLLLRLL : acceptedLeaves test 23 boxXLLRLLLRLL = some 19 := by
  join_triangle_counts leavesXLLRLLLRLLL, leavesXLLRLLLRLLR

private theorem leavesXLLRLLLRLR : acceptedLeaves test 23 boxXLLRLLLRLR = some 16 := by
  join_triangle_counts leavesXLLRLLLRLRL, leavesXLLRLLLRLRR

private theorem leavesXLLRLRLLLL : acceptedLeaves test 23 boxXLLRLRLLLL = some 16 := by
  join_triangle_counts leavesXLLRLRLLLLL, leavesXLLRLRLLLLR

private theorem leavesXLLRLRLLLR : acceptedLeaves test 23 boxXLLRLRLLLR = some 16 := by
  join_triangle_counts leavesXLLRLRLLLRL, leavesXLLRLRLLLRR

private theorem leavesXLLRLRLRLL : acceptedLeaves test 23 boxXLLRLRLRLL = some 16 := by
  join_triangle_counts leavesXLLRLRLRLLL, leavesXLLRLRLRLLR

private theorem leavesXLLRLRLRLR : acceptedLeaves test 23 boxXLLRLRLRLR = some 16 := by
  join_triangle_counts leavesXLLRLRLRLRL, leavesXLLRLRLRLRR

private theorem leavesXLLRLLLLL : acceptedLeaves test 24 boxXLLRLLLLL = some 40 := by
  join_triangle_counts leavesXLLRLLLLLL, leavesXLLRLLLLLR

private theorem leavesXLLRLLLLR : acceptedLeaves test 24 boxXLLRLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLLLRL : acceptedLeaves test 24 boxXLLRLLLRL = some 35 := by
  join_triangle_counts leavesXLLRLLLRLL, leavesXLLRLLLRLR

private theorem leavesXLLRLLLRR : acceptedLeaves test 24 boxXLLRLLLRR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLLL : acceptedLeaves test 24 boxXLLRLRLLL = some 32 := by
  join_triangle_counts leavesXLLRLRLLLL, leavesXLLRLRLLLR

private theorem leavesXLLRLRLLR : acceptedLeaves test 24 boxXLLRLRLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLRLRL : acceptedLeaves test 24 boxXLLRLRLRL = some 32 := by
  join_triangle_counts leavesXLLRLRLRLL, leavesXLLRLRLRLR

private theorem leavesXLLRLRLRR : acceptedLeaves test 24 boxXLLRLRLRR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLRLLLL : acceptedLeaves test 25 boxXLLRLLLL = some 46 := by
  join_triangle_counts leavesXLLRLLLLL, leavesXLLRLLLLR

private theorem leavesXLLRLLLR : acceptedLeaves test 25 boxXLLRLLLR = some 41 := by
  join_triangle_counts leavesXLLRLLLRL, leavesXLLRLLLRR

private theorem leavesXLLRLLRL : acceptedLeaves test 25 boxXLLRLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRLLRR : acceptedLeaves test 25 boxXLLRLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRLRLL : acceptedLeaves test 25 boxXLLRLRLL = some 38 := by
  join_triangle_counts leavesXLLRLRLLL, leavesXLLRLRLLR

private theorem leavesXLLRLRLR : acceptedLeaves test 25 boxXLLRLRLR = some 38 := by
  join_triangle_counts leavesXLLRLRLRL, leavesXLLRLRLRR

private theorem leavesXLLRLRRL : acceptedLeaves test 25 boxXLLRLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRLRRR : acceptedLeaves test 25 boxXLLRLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLRLLL : acceptedLeaves test 26 boxXLLRLLL = some 87 := by
  join_triangle_counts leavesXLLRLLLL, leavesXLLRLLLR

private theorem leavesXLLRLLR : acceptedLeaves test 26 boxXLLRLLR = some 10 := by
  join_triangle_counts leavesXLLRLLRL, leavesXLLRLLRR

private theorem leavesXLLRLRL : acceptedLeaves test 26 boxXLLRLRL = some 76 := by
  join_triangle_counts leavesXLLRLRLL, leavesXLLRLRLR

private theorem leavesXLLRLRR : acceptedLeaves test 26 boxXLLRLRR = some 10 := by
  join_triangle_counts leavesXLLRLRRL, leavesXLLRLRRR

private theorem leavesXLLRLL : acceptedLeaves test 27 boxXLLRLL = some 97 := by
  join_triangle_counts leavesXLLRLLL, leavesXLLRLLR

private theorem leavesXLLRLR : acceptedLeaves test 27 boxXLLRLR = some 86 := by
  join_triangle_counts leavesXLLRLRL, leavesXLLRLRR

private theorem leavesXLLRL : acceptedLeaves test 28 boxXLLRL = some 183 := by
  join_triangle_counts leavesXLLRLL, leavesXLLRLR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-422212465066), (-263882790667)⟩, ⟨307863255777, 615726511555⟩, ⟨0, 0⟩] = some 183 :=
  leavesXLLRL

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftRightLeft
