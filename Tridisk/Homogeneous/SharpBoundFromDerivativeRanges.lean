import Tridisk.Homogeneous.SharpBound
import Tridisk.Certificates.BalancedPlaneCover

/-! The intermediate balanced-plane range is certified. Only the five
derivative rectangles are hypotheses in this formulation. -/

namespace Tridisk

open Matrix
open scoped ENNReal Matrix
open Certificates.TriangleDerivativeChecks Certificates.BalancedPlane

theorem balanced_intermediate_range_certified : BalancedIntermediateRange := by
  intro x h₀ h₁ h₂ h₃
  exact intermediate_rectangle h₀ h₁ h₂ h₃

theorem homogeneous_schurAgler_upper_of_derivative_ranges (hc : TriangleChecksPass)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) :=
  homogeneous_schurAgler_upper_of_ranges hc balanced_intermediate_range_certified A hA

theorem homogeneous_equality_of_derivative_ranges (hc : TriangleChecksPass)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hzero : quadraticPolynomial A ≠ 0) :
    schurAglerNorm (quadraticPolynomial A) =
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) ↔
    IsEquilateralOrbit (quadraticPolynomial A) :=
  homogeneous_equality_of_ranges hc balanced_intermediate_range_certified A hA hzero

end Tridisk
