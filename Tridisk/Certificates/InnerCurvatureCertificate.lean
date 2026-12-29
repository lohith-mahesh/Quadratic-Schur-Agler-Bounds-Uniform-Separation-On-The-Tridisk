import Tridisk.Certificates.DerivativeCovers.InnerCurvature.InnerCurvatureRegion3
import Tridisk.Certificates.DerivativeCovers.InnerCurvature.InnerCurvatureRegion130
import Tridisk.Certificates.DerivativeCovers.InnerCurvature.InnerCurvatureRegion258
import Tridisk.Certificates.DerivativeCovers.InnerCurvature.InnerCurvatureRegion385

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem innerPiece2 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨0, 615726511555⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (307863255777) (615726511555) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece3 innerPiece130
private theorem innerPiece257 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨615726511555, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (615726511555) (923589767332) (1231453023110) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece258 innerPiece385
private theorem innerPiece1 : HasBounds .innerCurvature (RectB ⟨-140737488356, 140737488356⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) :=
  splitAxis1 .innerCurvature (0) (615726511555) (1231453023110) ⟨-140737488356, 140737488356⟩ ⟨0, 0⟩ innerPiece2 innerPiece257

theorem innerKernelBound : HasBounds .innerCurvature (initialBox .innerCurvature) := by
  have h : initialBox .innerCurvature = (RectB ⟨-140737488356, 140737488356⟩ ⟨0, 1231453023110⟩ ⟨0, 0⟩) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact innerPiece1

end Tridisk.Certificates.TriangleDerivativeChecks
