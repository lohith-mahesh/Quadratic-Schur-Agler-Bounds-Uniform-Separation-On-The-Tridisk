import Tridisk.Certificates.TriangleTraversal.MixedCurvature
import Tridisk.Certificates.TriangleTraversal.Literal.Monotonicity
import Tridisk.Certificates.TriangleTraversal.Literal.BroadCurvature
import Tridisk.Certificates.TriangleTraversal.Literal.InnerCurvature
import Tridisk.Certificates.TriangleTraversal.Literal.EpsilonSlope

/-! The five exact leaf counts of the original Appendix A.2 traversal.
The separate derivative certificates do not depend on this replay. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

theorem originalCounts :
    [check .monotonicity, check .broadCurvature, check .innerCurvature,
      check .epsilonSlope, check .mixedCurvature] =
    [some 429, some 758, some 251, some 1888, some 81] := by
  simp only [MonotonicityReplay.count, BroadCurvatureReplay.count,
    InnerCurvatureReplay.count, EpsilonSlopeReplay.count, MixedCurvature.count]

end Tridisk.Certificates.TriangleDerivativeChecks
