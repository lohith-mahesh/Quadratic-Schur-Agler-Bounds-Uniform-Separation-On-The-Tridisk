import Tridisk.ContactGeometry.ContactAtomSupportCardinality
import Tridisk.ContactGeometry.ScalarNormalRepresentation

/-! The nineteen- and sixteen-contact bounds for scalar supporting
normals, with convex-hull membership proved by separation. -/

namespace Tridisk.ContactGeometry

open Set Module

/-- A scalar supporting normal needs at most nineteen actual contact atoms. -/
theorem scalarSupportingNormal_support_nineteen (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1)
    (N : QuadraticRealNormal) (hN : N p=1)
    (hDom : ∀ a, N a≤(polydiskNorm (quadraticCoefficientPolynomial a)).toReal) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆Set.range (contactNormalAtom p) ∧
      N.toLinearMap∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧
      t.card≤19 := by
  have h0 : p≠0 := by
    intro h
    simp [h] at hN
  exact contactNormalAtom_support_nineteen p h0
    (scalarSupportingNormal_mem_contactConvexHull p hp N hN hDom)

/-- The sixteen-contact refinement does not assume a dimension drop:
the square and lower-term coefficients give four independent tangents. -/
theorem scalarSupportingNormal_support_sixteen (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p)≤1)
    (hSquares : ∀ j, p (squareCoefficientSlot j)≠0)
    (hLower : ∃ i, (∑ j,quadraticExponent i j)<2 ∧ p i≠0)
    (N : QuadraticRealNormal) (hN : N p=1)
    (hDom : ∀ a, N a≤(polydiskNorm (quadraticCoefficientPolynomial a)).toReal) :
    ∃ t : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients))⊆Set.range (contactNormalAtom p) ∧
      N.toLinearMap∈convexHull ℝ (t : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧
      t.card≤16 :=
  contactNormalAtom_support_sixteen p hp hSquares hLower
    (scalarSupportingNormal_mem_contactConvexHull p hp N hN hDom)

end Tridisk.ContactGeometry
