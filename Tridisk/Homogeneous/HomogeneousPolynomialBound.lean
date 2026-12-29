import Tridisk.Foundations.HomogeneousQuadraticRepresentation
import Tridisk.Homogeneous.SharpBoundFromDerivativeRanges

/-! State the comparison for homogeneous polynomials directly, rather
than using the coefficient matrix as the input. -/

namespace Tridisk

open scoped ENNReal
open Certificates.TriangleDerivativeChecks

theorem homogeneousPolynomial_schurAgler_upper_of_derivative_ranges
    (hc : TriangleChecksPass) (p : Polynomial 3) (hp : p.IsHomogeneous 2) :
    schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p := by
  obtain ⟨A,hA,rfl⟩ := exists_symmetric_quadraticPolynomial p hp
  exact homogeneous_schurAgler_upper_of_derivative_ranges hc A hA

theorem homogeneousPolynomial_equality_of_derivative_ranges
    (hc : TriangleChecksPass) (p : Polynomial 3) (hp : p.IsHomogeneous 2) (hn : p ≠ 0) :
    schurAglerNorm p = ENNReal.ofReal gamma * polydiskNorm p ↔ IsEquilateralOrbit p := by
  obtain ⟨A,hA,rfl⟩ := exists_symmetric_quadraticPolynomial p hp
  exact homogeneous_equality_of_derivative_ranges hc A hA hn

end Tridisk
