import Tridisk.RealGraded.TriangleRecovery
import Tridisk.RealGraded.RealTriangle
import Tridisk.RealGraded.CovarianceDefect

/-! The complete real graded estimate on the span of at most two directions. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix

noncomputable section
variable {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

theorem complete_bound_planar (p : a → a → Polynomial 3)
    (hcard : Fintype.card n ≤ 2) (V : Matrix n (Fin 3) ℝ)
    (hV : Function.Surjective V.mulVec) (hdiag : ∀ i, (Vᵀ * V) i i = 1)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r) :
    ‖gradedEval p (fun i k => (V k i : ℂ)) (fun i k => (V k i : ℂ))‖ ≤ gamma * r := by
  obtain ⟨Ω, inst, ⟨T⟩⟩ := exists_realTriangle hcard V hV hdiag
  letI := inst
  let μ := T.measure
  let K := T.coefficients
  have hNs : μ.covarianceMatrixᵀ = μ.covarianceMatrix := by
    ext i j
    exact μ.covariance_symm j i
  obtain ⟨hₗ, h₀⟩ := μ.normalizedCovariance_bounds K T.lower T.upper
  exact complete_bound_from_triangle p V μ K T.recover hNs h₀
    (TriangleMeasure.covarianceFactor_defect V K μ T.recover) hₗ hr hp

end
end Tridisk.RealGraded
