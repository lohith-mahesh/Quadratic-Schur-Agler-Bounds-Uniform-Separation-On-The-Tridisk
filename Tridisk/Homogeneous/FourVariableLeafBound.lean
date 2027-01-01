import Tridisk.Homogeneous.FourVariableLeafReduction
import Tridisk.Homogeneous.CertifiedSharpBound

/-! The sharp four-variable leaf corollary, with the core comparison
discharged by the existing certified homogeneous tridisk theorem. -/

namespace Tridisk

open scoped ENNReal Matrix

/-- The sharp tridisk comparison remains valid after attaching one pendant
or isolated coordinate to a homogeneous tridisk quadratic. -/
theorem fourVariable_pendant_schurAgler_upper
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (p : Fin 3) (a b : ℂ) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p a b)) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial (pendantMatrix A p a b)) :=
  fourVariable_pendant_schurAgler_upper_of_core homogeneous_schurAgler_upper A hA p a b

/-- A four-variable homogeneous quadratic with a vertex of mixed degree
at most one satisfies the sharp tridisk comparison. -/
theorem fourVariable_schurAgler_upper_of_sparse_row
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.IsSymm) (i j : Fin 4) (hij : i ≠ j)
    (hsparse : ∀ k, k ≠ i → k ≠ j → M i k = 0) :
    schurAglerNorm (quadraticPolynomial M) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial M) :=
  fourVariable_schurAgler_upper_of_sparse_row_of_core
    homogeneous_schurAgler_upper M hM i j hij hsparse

/-- A free lift in relabeled pendant form is bounded by the sharp tridisk
factor times the scalar norm of the original polynomial. -/
theorem homogeneousLift_schurAgler_upper_of_pendant
    (q : Polynomial 3) (hq : q.totalDegree ≤ 2) (σ : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (p : Fin 3) (a b : ℂ)
    (hshape : homogeneousLift q =
      MvPolynomial.rename σ (quadraticPolynomial (pendantMatrix A p a b))) :
    schurAglerNorm (homogeneousLift q) ≤ ENNReal.ofReal gamma * polydiskNorm q :=
  homogeneousLift_schurAgler_upper_of_pendant_of_core
    homogeneous_schurAgler_upper q hq σ A hA p a b hshape

/-- The free-lift comparison for a symmetric coefficient matrix whose mixed
graph has a pendant or isolated vertex. -/
theorem homogeneousLift_schurAgler_upper_of_sparse_row
    (q : Polynomial 3) (hq : q.totalDegree ≤ 2)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.IsSymm)
    (hMlift : quadraticPolynomial M = homogeneousLift q)
    (i j : Fin 4) (hij : i ≠ j) (hsparse : ∀ k, k ≠ i → k ≠ j → M i k = 0) :
    schurAglerNorm (homogeneousLift q) ≤ ENNReal.ofReal gamma * polydiskNorm q :=
  homogeneousLift_schurAgler_upper_of_sparse_row_of_core
    homogeneous_schurAgler_upper q hq M hM hMlift i j hij hsparse

end Tridisk
