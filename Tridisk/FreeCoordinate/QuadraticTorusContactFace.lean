import Tridisk.FreeCoordinate.TorusContactFace
import Tridisk.ContactGeometry.OrdinaryChartCompactness

/-! The compact flat-face construction in the repository's ordinary
coefficient chart for degree-at-most-two tridisk polynomials. -/

namespace Tridisk.FreeCoordinate

open ContactGeometry FiniteMoments

noncomputable abbrev ordinaryChartExponents (a : OrdinaryCoefficient) : Fin 3 →₀ ℕ := asFinsupp a.val

theorem ordinaryChartExponents_injective : Function.Injective ordinaryChartExponents :=
  fun _ _ h ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem coefficientPolynomial_ordinaryChart (x : OrdinaryChart) :
    coefficientPolynomial ordinaryChartExponents x = chartPoly x :=
  (chartPoly_apply x).symm

theorem scalarUnitBall_ordinaryChart :
    torusCoefficientBall ordinaryChartExponents = {x : OrdinaryChart | scalarChartNorm x ≤ 1} := by
  ext x
  change (∀ z : Torus 3, ‖MvPolynomial.eval z.val (coefficientPolynomial ordinaryChartExponents x)‖ ≤ 1) ↔
    scalarChartNorm x ≤ 1
  rw [coefficientPolynomial_ordinaryChart]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := exists_torus_norming_point (chartPoly x)
    rw [scalarChartNorm, hz, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact hx z
  · intro hx z
    exact (scalarChartNorm_ge_eval x z).trans hx

/-- In the full degree-two chart, every real continuous linear objective
attains its flat-face maximum at a scalar extreme point. -/
theorem exists_quadraticTorusFlatFace_extreme_argmax (z : Torus 3) (v : Fin 3 → ℝ)
    (p : OrdinaryChart) (hp : scalarChartNorm p ≤ 1)
    (hv : ‖MvPolynomial.eval z.val (chartPoly p)‖ = 1)
    (hflat : torusContactHessian (chartPoly p) z.val v v = 0)
    (L : OrdinaryChart →L[ℝ] ℝ) :
    ∃ q ∈ ({x : OrdinaryChart | scalarChartNorm x ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      q ∈ torusFlatFace ordinaryChartExponents z v p ∧
        ∀ y ∈ torusFlatFace ordinaryChartExponents z v p, L y ≤ L q := by
  have hp' : p ∈ torusCoefficientBall ordinaryChartExponents := by
    rwa [scalarUnitBall_ordinaryChart]
  have hv' : ‖coefficientMoment ordinaryChartExponents z.val v 0 p‖ = 1 := by
    rwa [coefficientMoment_zero, coefficientPolynomial_ordinaryChart]
  have hm' : torusContactHessian (coefficientPolynomial ordinaryChartExponents p) z.val v v = 0 := by
    rwa [coefficientPolynomial_ordinaryChart]
  simpa only [scalarUnitBall_ordinaryChart] using
    exists_torusFlatFace_extreme_argmax ordinaryChartExponents ordinaryChartExponents_injective z v p hp' hv' hm' L

end Tridisk.FreeCoordinate
