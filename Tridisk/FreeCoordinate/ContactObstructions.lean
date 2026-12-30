import Tridisk.FreeCoordinate.SmallTiltFourContactObstruction
import Tridisk.FreeCoordinate.FlatContactObstruction
import Tridisk.FreeCoordinate.FlatExterior

/-! Theorem 9.3: the free-coordinate bound fails at scalar extreme
quadratics both with exactly four nondegenerate contacts and with a
degenerate contact. The pinned estimates concern the specified witnesses,
not every extreme point of the flat face. -/

namespace Tridisk.FreeCoordinate

open ContactGeometry FiniteMoments MvPolynomial
open Certificates.PinnedDual FourContact
open scoped ENNReal

/-- The exact rational four-contact construction uses the same polynomial
for its contact, pinned, and free assertions. -/
theorem pinLift_exactFreeLift : pinLift exactFreeLift = exactPinnedPolynomial := by
  apply MvPolynomial.funext
  intro w
  rw [eval_pinLift, exactFreeLift, freeLift_eval _ _ (by simp), exactPinnedPolynomial_eval]
  simp only [Fin.cases_zero, one_pow, one_mul, div_one]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem degenerate_contact_obstruction :
    ∃ x ∈ ({y : OrdinaryChart | scalarChartNorm y ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      ‖eval flatContactPoint.val (chartPoly x)‖ = 1 ∧ flatNullDirection ≠ 0 ∧
      (∀ u, torusContactHessian (chartPoly x) flatContactPoint.val flatNullDirection u = 0) ∧
      ENNReal.ofReal gamma * polydiskNorm (chartFreeLift x) < schurAglerNorm (chartFreeLift x) :=
  flat_extreme_separation_of_torus_bound (flatPoint_bound_of_canonical flatExterior_certified)

theorem contactObstructions :
    (exactCoefficient ∈ scalarUnitBall.extremePoints ℝ ∧
      Function.Injective pointValue ∧
      (∀ k v, v ≠ 0 → angularSecond exactCoefficient (pointValue k) v < 0) ∧
      (∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) →
        (‖evalQuadratic exactCoefficient p‖ = 1 ↔ ∃ s, p = pointValue s)) ∧
      pinnedNorm 2 exactPinnedPolynomial < ENNReal.ofReal (111 / 100 : ℝ) ∧
      ENNReal.ofReal gamma * polydiskNorm exactFreeLift < schurAglerNorm exactFreeLift) ∧
    (∃ x ∈ ({y : OrdinaryChart | scalarChartNorm y ≤ 1} : Set OrdinaryChart).extremePoints ℝ,
      ‖eval flatContactPoint.val (chartPoly x)‖ = 1 ∧ flatNullDirection ≠ 0 ∧
      (∀ u, torusContactHessian (chartPoly x) flatContactPoint.val flatNullDirection u = 0) ∧
      ENNReal.ofReal gamma * polydiskNorm (chartFreeLift x) < schurAglerNorm (chartFreeLift x)) ∧
    ∀ flat : Bool, pinnedNorm 2 (pinnedBasePolynomial flat) < ENNReal.ofReal (111 / 100 : ℝ) :=
  ⟨smallTilt_four_contact_obstruction, degenerate_contact_obstruction, pinnedBasePolynomial_norm_lt⟩

end Tridisk.FreeCoordinate
