import Tridisk.ContactGeometry.ContactNormalAtoms
import Tridisk.ContactGeometry.ContactSupportCardinality

/-! Cardinality bounds for convex combinations of actual contact atoms. -/

namespace Tridisk.ContactGeometry

open Set Module

/-- The nineteen-contact support bound for actual phased evaluations, when
the prescribed normal belongs to their convex hull. -/
theorem contactNormalAtom_support_nineteen (p : TridiskQuadraticCoefficients)
    (hp : p≠0) {N : Module.Dual ℝ TridiskQuadraticCoefficients}
    (hN : N∈convexHull ℝ (Set.range (contactNormalAtom p))) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆Set.range (contactNormalAtom p) ∧
        N∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧ t.card≤19 := by
  refine convex_contact_support_card_le_nineteen hp ?_ ?_ hN
  · rintro _ ⟨z,rfl⟩
    exact contactNormalAtom_outputPhase p z
  · rintro _ ⟨z,rfl⟩
    exact contactNormalAtom_normalized p z

/-- The sixteen-contact support bound for actual phased evaluations under
the nonzero-square and lower-term hypotheses. -/
theorem contactNormalAtom_support_sixteen (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1)
    (hSquares : ∀ j, p (squareCoefficientSlot j)≠0)
    (hLower : ∃ i, (∑ j,quadraticExponent i j)<2 ∧ p i≠0)
    {N : Module.Dual ℝ TridiskQuadraticCoefficients}
    (hN : N∈convexHull ℝ (Set.range (contactNormalAtom p))) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆Set.range (contactNormalAtom p) ∧
        N∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧ t.card≤16 := by
  refine convex_contact_support_card_le_sixteen hSquares hLower ?_ ?_ hN
  · rintro _ ⟨z,rfl⟩ j
    cases j using Fin.cases with
    | zero => exact contactNormalAtom_outputPhase p z
    | succ j => exact contactNormalAtom_coordinatePhase p hp z j
  · rintro _ ⟨z,rfl⟩
    exact contactNormalAtom_normalized p z

end Tridisk.ContactGeometry
