import Tridisk.Certificates.TriangleTraversal.Join

namespace Tridisk.Certificates.TriangleDerivativeChecks

namespace MixedCurvature

private def test : Test := .mixedCurvature

private def boxRoot := initialBox test
private def boxL := child boxRoot false
private def boxR := child boxRoot true
private def boxLL := child boxL false
private def boxLR := child boxL true
private def boxRL := child boxR false
private def boxRR := child boxR true
private def boxLLL := child boxLL false
private def boxLLR := child boxLL true
private def boxLRL := child boxLR false
private def boxLRR := child boxLR true
private def boxRLL := child boxRL false
private def boxRLR := child boxRL true
private def boxRRL := child boxRR false
private def boxRRR := child boxRR true
private def boxLLLL := child boxLLL false
private def boxLLLR := child boxLLL true
private def boxLLRL := child boxLLR false
private def boxLLRR := child boxLLR true
private def boxLRLL := child boxLRL false
private def boxLRLR := child boxLRL true
private def boxLRRL := child boxLRR false
private def boxLRRR := child boxLRR true
private def boxRLLL := child boxRLL false
private def boxRLLR := child boxRLL true
private def boxRLRL := child boxRLR false
private def boxRLRR := child boxRLR true
private def boxRRLL := child boxRRL false
private def boxRRLR := child boxRRL true
private def boxRRRL := child boxRRR false
private def boxRRRR := child boxRRR true

set_option maxRecDepth 80000
set_option maxHeartbeats 0

private theorem countLLLL : acceptedLeaves test 28 boxLLLL = some 4 := by
  decide +kernel

private theorem countLLLR : acceptedLeaves test 28 boxLLLR = some 4 := by
  decide +kernel

private theorem countLLL : acceptedLeaves test 29 boxLLL = some 8 := by
  have h : accept test boxLLL = false := by decide +kernel
  exact acceptedLeaves_join h countLLLL countLLLR

private theorem countLLRL : acceptedLeaves test 28 boxLLRL = some 4 := by
  decide +kernel

private theorem countLLRR : acceptedLeaves test 28 boxLLRR = some 4 := by
  decide +kernel

private theorem countLLR : acceptedLeaves test 29 boxLLR = some 8 := by
  have h : accept test boxLLR = false := by decide +kernel
  exact acceptedLeaves_join h countLLRL countLLRR

private theorem countLL : acceptedLeaves test 30 boxLL = some 16 := by
  have h : accept test boxLL = false := by decide +kernel
  exact acceptedLeaves_join h countLLL countLLR

private theorem countLRLL : acceptedLeaves test 28 boxLRLL = some 4 := by
  decide +kernel

private theorem countLRLR : acceptedLeaves test 28 boxLRLR = some 4 := by
  decide +kernel

private theorem countLRL : acceptedLeaves test 29 boxLRL = some 8 := by
  have h : accept test boxLRL = false := by decide +kernel
  exact acceptedLeaves_join h countLRLL countLRLR

private theorem countLRRL : acceptedLeaves test 28 boxLRRL = some 4 := by
  decide +kernel

private theorem countLRRR : acceptedLeaves test 28 boxLRRR = some 4 := by
  decide +kernel

private theorem countLRR : acceptedLeaves test 29 boxLRR = some 8 := by
  have h : accept test boxLRR = false := by decide +kernel
  exact acceptedLeaves_join h countLRRL countLRRR

private theorem countLR : acceptedLeaves test 30 boxLR = some 16 := by
  have h : accept test boxLR = false := by decide +kernel
  exact acceptedLeaves_join h countLRL countLRR

private theorem countL : acceptedLeaves test 31 boxL = some 32 := by
  have h : accept test boxL = false := by decide +kernel
  exact acceptedLeaves_join h countLL countLR

private theorem countRLLL : acceptedLeaves test 28 boxRLLL = some 4 := by
  decide +kernel

private theorem countRLLR : acceptedLeaves test 28 boxRLLR = some 4 := by
  decide +kernel

private theorem countRLL : acceptedLeaves test 29 boxRLL = some 8 := by
  have h : accept test boxRLL = false := by decide +kernel
  exact acceptedLeaves_join h countRLLL countRLLR

private theorem countRLRL : acceptedLeaves test 28 boxRLRL = some 4 := by
  decide +kernel

private theorem countRLRR : acceptedLeaves test 28 boxRLRR = some 5 := by
  decide +kernel

private theorem countRLR : acceptedLeaves test 29 boxRLR = some 9 := by
  have h : accept test boxRLR = false := by decide +kernel
  exact acceptedLeaves_join h countRLRL countRLRR

private theorem countRL : acceptedLeaves test 30 boxRL = some 17 := by
  have h : accept test boxRL = false := by decide +kernel
  exact acceptedLeaves_join h countRLL countRLR

private theorem countRRLL : acceptedLeaves test 28 boxRRLL = some 8 := by
  decide +kernel

private theorem countRRLR : acceptedLeaves test 28 boxRRLR = some 8 := by
  decide +kernel

private theorem countRRL : acceptedLeaves test 29 boxRRL = some 16 := by
  have h : accept test boxRRL = false := by decide +kernel
  exact acceptedLeaves_join h countRRLL countRRLR

private theorem countRRRL : acceptedLeaves test 28 boxRRRL = some 8 := by
  decide +kernel

private theorem countRRRR : acceptedLeaves test 28 boxRRRR = some 8 := by
  decide +kernel

private theorem countRRR : acceptedLeaves test 29 boxRRR = some 16 := by
  have h : accept test boxRRR = false := by decide +kernel
  exact acceptedLeaves_join h countRRRL countRRRR

private theorem countRR : acceptedLeaves test 30 boxRR = some 32 := by
  have h : accept test boxRR = false := by decide +kernel
  exact acceptedLeaves_join h countRRL countRRR

private theorem countR : acceptedLeaves test 31 boxR = some 49 := by
  have h : accept test boxR = false := by decide +kernel
  exact acceptedLeaves_join h countRL countRR

private theorem countRoot : acceptedLeaves test 32 boxRoot = some 81 := by
  have h : accept test boxRoot = false := by decide +kernel
  exact acceptedLeaves_join h countL countR

theorem count : check .mixedCurvature = some 81 := countRoot

end MixedCurvature

end Tridisk.Certificates.TriangleDerivativeChecks
