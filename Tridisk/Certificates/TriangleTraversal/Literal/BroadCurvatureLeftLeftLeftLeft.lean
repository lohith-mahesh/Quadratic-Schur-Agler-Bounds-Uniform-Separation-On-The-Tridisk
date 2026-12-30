import Tridisk.Certificates.TriangleTraversal.LiteralCheck

namespace Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftLeftLeft
private def test : Test := .broadCurvature
set_option maxRecDepth 25000
set_option maxHeartbeats 0

private def boxXLLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLL : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨0, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨0, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨0, 19241453486⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨19241453486, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨0, 38482906972⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨38482906972, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨38482906972, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨38482906972, 57724360458⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨57724360458, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨38482906972, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨76965813944, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨76965813944, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨76965813944, 96207267430⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨96207267430, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨76965813944, 115448720916⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨115448720916, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨115448720916, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨115448720916, 134690174402⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨134690174402, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨115448720916, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨0, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLLRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨0, 76965813944⟩, ⟨0, 0⟩]
private def boxXLLLLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨76965813944, 153931627888⟩, ⟨0, 0⟩]
private def boxXLLLLR : Box 3 := ![⟨(-422212465066), (-263882790667)⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLL : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨153931627888, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨153931627888, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨153931627888, 173173081374⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨173173081374, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨153931627888, 192414534860⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨192414534860, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨192414534860, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨192414534860, 211655988346⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨211655988346, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨192414534860, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLLR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRLR : Box 3 := ![⟨(-422212465066), (-343047627867)⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLL : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨230897441832, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨230897441832, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLLLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨230897441832, 250138895318⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLLLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨250138895318, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLLR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨230897441832, 269380348804⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLR : Box 3 := ![⟨(-422212465066), (-382630046467)⟩, ⟨269380348804, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLRL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨269380348804, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLRLL : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨269380348804, 288621802290⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLRLR : Box 3 := ![⟨(-422212465066), (-402421255767)⟩, ⟨288621802290, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRLRR : Box 3 := ![⟨(-402421255767), (-382630046467)⟩, ⟨269380348804, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRLRR : Box 3 := ![⟨(-382630046467), (-343047627867)⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨153931627888, 307863255777⟩, ⟨0, 0⟩]
private def boxXLLLLRRL : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨153931627888, 230897441832⟩, ⟨0, 0⟩]
private def boxXLLLLRRR : Box 3 := ![⟨(-343047627867), (-263882790667)⟩, ⟨230897441832, 307863255777⟩, ⟨0, 0⟩]

private theorem leavesXLLLLLLLLLLL : acceptedLeaves test 21 boxXLLLLLLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLLLR : acceptedLeaves test 21 boxXLLLLLLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLRLL : acceptedLeaves test 21 boxXLLLLLLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLRLR : acceptedLeaves test 21 boxXLLLLLLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLLLL : acceptedLeaves test 21 boxXLLLLLLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLLLR : acceptedLeaves test 21 boxXLLLLLLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLRLL : acceptedLeaves test 21 boxXLLLLLLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLRLR : acceptedLeaves test 21 boxXLLLLLLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLLLL : acceptedLeaves test 21 boxXLLLLRLLLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLLLR : acceptedLeaves test 21 boxXLLLLRLLLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLRLL : acceptedLeaves test 21 boxXLLLLRLLLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLRLR : acceptedLeaves test 21 boxXLLLLRLLLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLLLL : acceptedLeaves test 21 boxXLLLLRLRLLLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLLLR : acceptedLeaves test 21 boxXLLLLRLRLLLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLRLL : acceptedLeaves test 21 boxXLLLLRLRLRLL = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLRLR : acceptedLeaves test 21 boxXLLLLRLRLRLR = some 8 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLLL : acceptedLeaves test 22 boxXLLLLLLLLLL = some 16 := by
  join_triangle_counts leavesXLLLLLLLLLLL, leavesXLLLLLLLLLLR

private theorem leavesXLLLLLLLLLR : acceptedLeaves test 22 boxXLLLLLLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLRL : acceptedLeaves test 22 boxXLLLLLLLLRL = some 16 := by
  join_triangle_counts leavesXLLLLLLLLRLL, leavesXLLLLLLLLRLR

private theorem leavesXLLLLLLLLRR : acceptedLeaves test 22 boxXLLLLLLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLLL : acceptedLeaves test 22 boxXLLLLLLRLLL = some 16 := by
  join_triangle_counts leavesXLLLLLLRLLLL, leavesXLLLLLLRLLLR

private theorem leavesXLLLLLLRLLR : acceptedLeaves test 22 boxXLLLLLLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRLRL : acceptedLeaves test 22 boxXLLLLLLRLRL = some 16 := by
  join_triangle_counts leavesXLLLLLLRLRLL, leavesXLLLLLLRLRLR

private theorem leavesXLLLLLLRLRR : acceptedLeaves test 22 boxXLLLLLLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLLL : acceptedLeaves test 22 boxXLLLLRLLLLL = some 16 := by
  join_triangle_counts leavesXLLLLRLLLLLL, leavesXLLLLRLLLLLR

private theorem leavesXLLLLRLLLLR : acceptedLeaves test 22 boxXLLLLRLLLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLLRL : acceptedLeaves test 22 boxXLLLLRLLLRL = some 16 := by
  join_triangle_counts leavesXLLLLRLLLRLL, leavesXLLLLRLLLRLR

private theorem leavesXLLLLRLLLRR : acceptedLeaves test 22 boxXLLLLRLLLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLLL : acceptedLeaves test 22 boxXLLLLRLRLLL = some 16 := by
  join_triangle_counts leavesXLLLLRLRLLLL, leavesXLLLLRLRLLLR

private theorem leavesXLLLLRLRLLR : acceptedLeaves test 22 boxXLLLLRLRLLR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRLRL : acceptedLeaves test 22 boxXLLLLRLRLRL = some 16 := by
  join_triangle_counts leavesXLLLLRLRLRLL, leavesXLLLLRLRLRLR

private theorem leavesXLLLLRLRLRR : acceptedLeaves test 22 boxXLLLLRLRLRR = some 4 := by
  check_triangle_leaf

private theorem leavesXLLLLLLLLL : acceptedLeaves test 23 boxXLLLLLLLLL = some 20 := by
  join_triangle_counts leavesXLLLLLLLLLL, leavesXLLLLLLLLLR

private theorem leavesXLLLLLLLLR : acceptedLeaves test 23 boxXLLLLLLLLR = some 20 := by
  join_triangle_counts leavesXLLLLLLLLRL, leavesXLLLLLLLLRR

private theorem leavesXLLLLLLRLL : acceptedLeaves test 23 boxXLLLLLLRLL = some 20 := by
  join_triangle_counts leavesXLLLLLLRLLL, leavesXLLLLLLRLLR

private theorem leavesXLLLLLLRLR : acceptedLeaves test 23 boxXLLLLLLRLR = some 20 := by
  join_triangle_counts leavesXLLLLLLRLRL, leavesXLLLLLLRLRR

private theorem leavesXLLLLRLLLL : acceptedLeaves test 23 boxXLLLLRLLLL = some 20 := by
  join_triangle_counts leavesXLLLLRLLLLL, leavesXLLLLRLLLLR

private theorem leavesXLLLLRLLLR : acceptedLeaves test 23 boxXLLLLRLLLR = some 20 := by
  join_triangle_counts leavesXLLLLRLLLRL, leavesXLLLLRLLLRR

private theorem leavesXLLLLRLRLL : acceptedLeaves test 23 boxXLLLLRLRLL = some 20 := by
  join_triangle_counts leavesXLLLLRLRLLL, leavesXLLLLRLRLLR

private theorem leavesXLLLLRLRLR : acceptedLeaves test 23 boxXLLLLRLRLR = some 20 := by
  join_triangle_counts leavesXLLLLRLRLRL, leavesXLLLLRLRLRR

private theorem leavesXLLLLLLLL : acceptedLeaves test 24 boxXLLLLLLLL = some 40 := by
  join_triangle_counts leavesXLLLLLLLLL, leavesXLLLLLLLLR

private theorem leavesXLLLLLLLR : acceptedLeaves test 24 boxXLLLLLLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLLLLLRL : acceptedLeaves test 24 boxXLLLLLLRL = some 40 := by
  join_triangle_counts leavesXLLLLLLRLL, leavesXLLLLLLRLR

private theorem leavesXLLLLLLRR : acceptedLeaves test 24 boxXLLLLLLRR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLLLRLLL : acceptedLeaves test 24 boxXLLLLRLLL = some 40 := by
  join_triangle_counts leavesXLLLLRLLLL, leavesXLLLLRLLLR

private theorem leavesXLLLLRLLR : acceptedLeaves test 24 boxXLLLLRLLR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLLLRLRL : acceptedLeaves test 24 boxXLLLLRLRL = some 40 := by
  join_triangle_counts leavesXLLLLRLRLL, leavesXLLLLRLRLR

private theorem leavesXLLLLRLRR : acceptedLeaves test 24 boxXLLLLRLRR = some 6 := by
  check_triangle_leaf

private theorem leavesXLLLLLLL : acceptedLeaves test 25 boxXLLLLLLL = some 46 := by
  join_triangle_counts leavesXLLLLLLLL, leavesXLLLLLLLR

private theorem leavesXLLLLLLR : acceptedLeaves test 25 boxXLLLLLLR = some 46 := by
  join_triangle_counts leavesXLLLLLLRL, leavesXLLLLLLRR

private theorem leavesXLLLLLRL : acceptedLeaves test 25 boxXLLLLLRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLLLRR : acceptedLeaves test 25 boxXLLLLLRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLLRLL : acceptedLeaves test 25 boxXLLLLRLL = some 46 := by
  join_triangle_counts leavesXLLLLRLLL, leavesXLLLLRLLR

private theorem leavesXLLLLRLR : acceptedLeaves test 25 boxXLLLLRLR = some 46 := by
  join_triangle_counts leavesXLLLLRLRL, leavesXLLLLRLRR

private theorem leavesXLLLLRRL : acceptedLeaves test 25 boxXLLLLRRL = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLLRRR : acceptedLeaves test 25 boxXLLLLRRR = some 5 := by
  check_triangle_leaf

private theorem leavesXLLLLLL : acceptedLeaves test 26 boxXLLLLLL = some 92 := by
  join_triangle_counts leavesXLLLLLLL, leavesXLLLLLLR

private theorem leavesXLLLLLR : acceptedLeaves test 26 boxXLLLLLR = some 10 := by
  join_triangle_counts leavesXLLLLLRL, leavesXLLLLLRR

private theorem leavesXLLLLRL : acceptedLeaves test 26 boxXLLLLRL = some 92 := by
  join_triangle_counts leavesXLLLLRLL, leavesXLLLLRLR

private theorem leavesXLLLLRR : acceptedLeaves test 26 boxXLLLLRR = some 10 := by
  join_triangle_counts leavesXLLLLRRL, leavesXLLLLRRR

private theorem leavesXLLLLL : acceptedLeaves test 27 boxXLLLLL = some 102 := by
  join_triangle_counts leavesXLLLLLL, leavesXLLLLLR

private theorem leavesXLLLLR : acceptedLeaves test 27 boxXLLLLR = some 102 := by
  join_triangle_counts leavesXLLLLRL, leavesXLLLLRR

private theorem leavesXLLLL : acceptedLeaves test 28 boxXLLLL = some 204 := by
  join_triangle_counts leavesXLLLLL, leavesXLLLLR

theorem count :
    acceptedLeaves .broadCurvature 28 ![⟨(-422212465066), (-263882790667)⟩, ⟨0, 307863255777⟩, ⟨0, 0⟩] = some 204 :=
  leavesXLLLL

end Tridisk.Certificates.TriangleDerivativeChecks.BroadCurvatureReplayLeftLeftLeftLeft
