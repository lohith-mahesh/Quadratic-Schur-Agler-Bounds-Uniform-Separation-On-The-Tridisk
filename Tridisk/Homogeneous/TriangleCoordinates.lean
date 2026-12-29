import Tridisk.Foundations.QuadraticPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose

/-! Euclidean energy and column pairings for the weighted unitary
coordinates used in the triangle reduction. -/

namespace Tridisk

open scoped Matrix
open ComplexConjugate

/-- Apply the diagonal square-root mass before the unitary change of basis. -/
noncomputable def weightedUnitaryCoordinates {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (mass : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  W *ᵥ fun j => (Real.sqrt (mass j) : ℂ) * z j

/-- The contribution of one torus coordinate to the weighted unitary image. -/
noncomputable def weightedUnitaryColumn {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (mass : Fin d → ℝ) (z : Fin d → ℂ) (j : Fin d) : Fin d → ℂ :=
  W *ᵥ Pi.single j ((Real.sqrt (mass j) : ℂ) * z j)

private theorem unitary_dot_preserves {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : Wᴴ * W = 1) (x y : Fin d → ℂ) :
    dotProduct (star (W *ᵥ x)) (W *ᵥ y) = dotProduct (star x) y := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW,
    Matrix.one_mulVec]

private theorem re_dot_self_eq_normSq {d : ℕ} (x : Fin d → ℂ) :
    (dotProduct (star x) x).re = ∑ j, ‖x j‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Unitary changes of coordinates preserve the sum of squared moduli. -/
theorem sum_normSq_unitary_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (hW : Wᴴ * W = 1) (v : Fin d → ℂ) :
    (∑ i, ‖(W *ᵥ v) i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  rw [← re_dot_self_eq_normSq, unitary_dot_preserves hW, re_dot_self_eq_normSq]

private theorem coordinate_weight_normSq {m : ℝ} (hm : 0 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Real.sqrt m : ℂ) * z‖ ^ 2 = m := by
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hm]

theorem weightedUnitaryCoordinates_energy {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : Wᴴ * W = 1) (mass : Fin d → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (z : Torus d) :
    ∑ i, ‖weightedUnitaryCoordinates W mass z.val i‖ ^ 2 = ∑ i, mass i := by
  unfold weightedUnitaryCoordinates
  rw [← re_dot_self_eq_normSq, unitary_dot_preserves hW, re_dot_self_eq_normSq]
  exact Finset.sum_congr rfl fun i _ => coordinate_weight_normSq (hm i) (z.property i)

theorem weightedUnitaryColumn_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (mass : Fin d → ℝ) (z : Fin d → ℂ) (j i : Fin d) :
    weightedUnitaryColumn W mass z j i = W i j * ((Real.sqrt (mass j) : ℂ) * z j) := by
  simp [weightedUnitaryColumn, Matrix.mulVec, dotProduct_single]

/-- At the torus, the full Hermitian pairing with a single column
contribution equals its mass and has no imaginary part. -/
theorem weightedUnitaryColumn_pair {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : Wᴴ * W = 1) (mass : Fin d → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (z : Torus d) (j : Fin d) :
    dotProduct (star (weightedUnitaryCoordinates W mass z.val))
      (weightedUnitaryColumn W mass z.val j) = (mass j : ℂ) := by
  rw [weightedUnitaryCoordinates, weightedUnitaryColumn, unitary_dot_preserves hW,
    dotProduct_single, Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    ← Complex.sq_norm, coordinate_weight_normSq (hm j) (z.property j)]

theorem weightedUnitaryColumn_energy {d : ℕ}
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : Wᴴ * W = 1) (mass : Fin d → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (z : Torus d) (j : Fin d) :
    ∑ i, ‖weightedUnitaryColumn W mass z.val j i‖ ^ 2 = mass j := by
  rw [← re_dot_self_eq_normSq, weightedUnitaryColumn, unitary_dot_preserves hW,
    re_dot_self_eq_normSq]
  have h (i : Fin d) :
      ‖(Pi.single j ((Real.sqrt (mass j) : ℂ) * z.val j) : Fin d → ℂ) i‖ ^ 2 =
        if i = j then mass j else 0 := by
    by_cases hi : i = j
    · subst i
      simpa using coordinate_weight_normSq (hm j) (z.property j)
    · simp [Pi.single_eq_of_ne hi, hi]
  simp [h]

private theorem eval_quadratic_eq_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (z : Fin d → ℂ) :
    MvPolynomial.eval z (quadraticPolynomial A) = dotProduct z (A *ᵥ z) := by
  simp only [eval_quadraticPolynomial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A congruence by a complex matrix becomes substitution into the
diagonal form, with no conjugation on the polynomial coordinates. -/
theorem eval_quadratic_congruence {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (s : Fin d → ℂ) (z : Fin d → ℂ) :
    MvPolynomial.eval z (quadraticPolynomial (Mᵀ * Matrix.diagonal s * M)) =
      ∑ i, s i * (M *ᵥ z) i ^ 2 := by
  rw [eval_quadratic_eq_dot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring

end Tridisk
