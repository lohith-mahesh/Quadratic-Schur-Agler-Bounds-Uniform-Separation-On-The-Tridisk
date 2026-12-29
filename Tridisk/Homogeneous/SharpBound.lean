import Tridisk.Homogeneous.HomogeneousRigidity
import Tridisk.Homogeneous.BalancedSmallPhase
import Tridisk.Homogeneous.BalancedLargePhase

/-! The homogeneous sharp bound and its equality classification follow
from the rectangular range checks. No analytic inequality beyond the
proved reductions is assumed. -/

namespace Tridisk

open Matrix
open scoped Matrix ENNReal
open Certificates.TriangleDerivativeChecks Certificates.BalancedPlane

/-- Exclusion on the explicit intermediate rectangle in the balanced
plane, to be supplied by an exact finite cover. -/
def BalancedIntermediateRange : Prop :=
  ∀ {x : Fin 2 → ℝ}, 0 ≤ x 0 → x 0 ≤ 9/32 → 1/16 ≤ x 1 → x 1 ≤ 9/16 → Excluded x

theorem balanced_phase_rigidity_of_range (hm : BalancedIntermediateRange) :
    BalancedPhaseRigidity :=
  balanced_plane_phase_rigidity balanced_small_phase_impossible hm
    large_phase_excluded zero_phase_forces_lambdaStar

theorem homogeneous_schurAgler_upper_of_ranges
    (hc : TriangleChecksPass) (hm : BalancedIntermediateRange)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) :=
  homogeneous_comparison_of_rigidity
    (normalized_homogeneous_rigidity_of_tests hc (balanced_phase_rigidity_of_range hm)) A hA

theorem homogeneous_equality_of_ranges
    (hc : TriangleChecksPass) (hm : BalancedIntermediateRange)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hzero : quadraticPolynomial A ≠ 0) :
    schurAglerNorm (quadraticPolynomial A) =
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) ↔
    IsEquilateralOrbit (quadraticPolynomial A) :=
  homogeneous_equality_of_rigidity
    (normalized_homogeneous_rigidity_of_tests hc (balanced_phase_rigidity_of_range hm)) A hA hzero

end Tridisk
