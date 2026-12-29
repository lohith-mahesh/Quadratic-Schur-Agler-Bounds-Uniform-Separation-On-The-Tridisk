import Tridisk.Homogeneous.SharpBound
import Tridisk.Foundations.HomogeneousQuadraticRepresentation
import Tridisk.Certificates.MonotonicityCertificate
import Tridisk.Certificates.BroadCurvatureCertificate
import Tridisk.Certificates.InnerCurvatureCertificate
import Tridisk.Certificates.EpsilonSlopeAnalytic
import Tridisk.Certificates.MixedCurvatureCertificate
import Tridisk.Certificates.BalancedPlaneCover

/-! The sharp homogeneous tridisk bound and its complete equality
classification, with all rectangular hypotheses discharged by exact
interval certificates. -/

namespace Tridisk

open Matrix
open scoped ENNReal Matrix
open Certificates.TriangleDerivativeChecks Certificates.BalancedPlane

private theorem certified_triangle_ranges : TriangleChecksPass :=
  ⟨monoKernelBound, broadKernelBound, innerKernelBound, epsilonSlope_analytic_bounds, mixedKernelBound⟩

private theorem certified_balanced_range : BalancedIntermediateRange := by
  intro x h₀ h₁ h₂ h₃
  exact intermediate_rectangle h₀ h₁ h₂ h₃

/-- The sharp scalar-to-operator comparison for complex homogeneous
quadratics on the tridisk. -/
theorem homogeneous_schurAgler_upper (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) :
    schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) :=
  homogeneous_schurAgler_upper_of_ranges certified_triangle_ranges certified_balanced_range A hA

/-- Equality for nonzero homogeneous quadratics is precisely the orbit of
the equilateral witness under complex rescaling and coordinate phases. -/
theorem homogeneous_equality_iff_equilateral_orbit
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hzero : quadraticPolynomial A ≠ 0) :
    schurAglerNorm (quadraticPolynomial A) =
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A) ↔
    IsEquilateralOrbit (quadraticPolynomial A) :=
  homogeneous_equality_of_ranges certified_triangle_ranges certified_balanced_range A hA hzero

/-- The equilateral witness shows that γ is the least homogeneous
comparison constant. -/
theorem homogeneous_sharp_constant :
    IsLeast {c : ℝ≥0∞ | ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm →
      schurAglerNorm (quadraticPolynomial A) ≤ c * polydiskNorm (quadraticPolynomial A)}
      (ENNReal.ofReal gamma) := by
  refine ⟨fun A hA => homogeneous_schurAgler_upper A hA, ?_⟩
  intro c hc
  have hA : Matrix.IsSymm (symmetricCoefficients (alpha : ℂ) (-1) : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp [symmetricCoefficients, Matrix.transpose_apply, eq_comm]
  have h := hc _ hA
  change schurAglerNorm equilateralPolynomial ≤ c * polydiskNorm equilateralPolynomial at h
  have hn : 0 < 3*(alpha+1)/gamma := div_pos (by linarith [alpha_bounds.1]) gamma_pos
  have hmult : ENNReal.ofReal gamma * ENNReal.ofReal (3*(alpha+1)/gamma) =
      ENNReal.ofReal (3*(alpha+1)) := by
    rw [← ENNReal.ofReal_mul gamma_pos.le]
    congr 1
    field_simp [gamma_pos.ne']
  rw [polydiskNorm_eq_torusNorm, equilateralPolynomial_torusNorm,
    equilateralPolynomial_schurAgler, ← hmult] at h
  exact (ENNReal.mul_le_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hn) ENNReal.ofReal_ne_top).mp h

theorem homogeneousPolynomial_schurAgler_upper (p : Polynomial 3) (hp : p.IsHomogeneous 2) :
    schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p := by
  obtain ⟨A,hA,rfl⟩ := exists_symmetric_quadraticPolynomial p hp
  exact homogeneous_schurAgler_upper A hA

theorem homogeneousPolynomial_equality_iff_equilateral_orbit
    (p : Polynomial 3) (hp : p.IsHomogeneous 2) (hn : p ≠ 0) :
    schurAglerNorm p = ENNReal.ofReal gamma * polydiskNorm p ↔ IsEquilateralOrbit p := by
  obtain ⟨A,hA,rfl⟩ := exists_symmetric_quadraticPolynomial p hp
  exact homogeneous_equality_iff_equilateral_orbit A hA hn

end Tridisk
