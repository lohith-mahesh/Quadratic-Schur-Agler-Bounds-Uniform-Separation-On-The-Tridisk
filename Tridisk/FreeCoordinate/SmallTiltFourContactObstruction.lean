import Tridisk.FreeCoordinate.FourContactOrbit
import Tridisk.FreeCoordinate.FourContactExistence
import Tridisk.FreeCoordinate.FourContactPinned
import Tridisk.FreeCoordinate.FourContactPlanar

/-! The small rational perturbation is a scalar-extreme quadratic with
exactly four nondegenerate torus contacts, a strict pinned bound, and a
strict separation for its independent free coordinate. -/

namespace Tridisk.FreeCoordinate.FourContact

open Tridisk.FiniteMoments
open scoped ENNReal

theorem smallTilt_four_contact_obstruction :
    exactCoefficient ∈ scalarUnitBall.extremePoints ℝ ∧
    Function.Injective pointValue ∧
    (∀ k v, v ≠ 0 → angularSecond exactCoefficient (pointValue k) v < 0) ∧
    (∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) →
      (‖evalQuadratic exactCoefficient p‖ = 1 ↔ ∃ s, p = pointValue s)) ∧
    pinnedNorm 2 exactPinnedPolynomial < ENNReal.ofReal (111 / 100 : ℝ) ∧
    ENNReal.ofReal gamma * polydiskNorm exactFreeLift < schurAglerNorm exactFreeLift := by
  obtain ⟨hext, hinj, hnondegenerate, hmax⟩ := exact_four_maxima_of_B1 fourContactCanonicalWitness
  exact ⟨hext, hinj, hnondegenerate, hmax, exact_pinned_lt,
    exactFreeLift_separation (extremePoints_subset hext)⟩

end Tridisk.FreeCoordinate.FourContact
