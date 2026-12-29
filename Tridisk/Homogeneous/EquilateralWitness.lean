import Tridisk.Foundations.QuadraticRealization
import Tridisk.Homogeneous.EquilateralGram
import Tridisk.Homogeneous.EquilateralPolynomial

/-! The operator half of the sharp equilateral witness, realized by three
commuting contractions on a four-dimensional complex Hilbert space. -/

namespace Tridisk

open scoped ENNReal

private noncomputable def complexVector (i : Fin 3) (k : Fin 2) : ℂ :=
  equilateralVector i k

private theorem complexVector_unit (i : Fin 3) : ∑ k, ‖complexVector i k‖ ^ 2 = 1 := by
  simp only [complexVector, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h : equilateralGram i i = 1 := by rw [equilateralGram_entry, if_pos rfl]
  simpa only [equilateralGram, pow_two] using h

private theorem complexVector_gram (i j : Fin 3) :
    (∑ k, complexVector i k * complexVector j k) = (equilateralGram i j : ℂ) := by
  simp [complexVector, equilateralGram]

/-- The concrete equilateral triple. -/
noncomputable def equilateralTuple : ContractionTuple 3 (ThreeGradeSpace (Fin 2)) :=
  varopoulosTuple complexVector (fun i => (complexVector_unit i).le)

private theorem equilateral_quadraticPairing (a b : ℂ) :
    quadraticPairing (symmetricCoefficients a b) complexVector = equilateralPair a b := by
  simp only [quadraticPairing, complexVector_gram, equilateralPair, symmetricCoefficients]

theorem equilateral_evaluation_norm (a b : ℂ) :
    ‖evaluate (quadraticPolynomial (symmetricCoefficients a b)) equilateralTuple‖ =
      ‖equilateralPair a b‖ := by
  rw [equilateralTuple, norm_evaluate_quadraticPolynomial_varopoulosTuple,
    equilateral_quadraticPairing]

/-- The actual commuting tuple gives the lower bound required by the manuscript. -/
theorem equilateralPolynomial_schurAgler_lower :
    ENNReal.ofReal (3 * (alpha + 1)) ≤ schurAglerNorm equilateralPolynomial := by
  have h := evaluation_le_schurAglerNorm equilateralPolynomial equilateralTuple
  rw [equilateralPolynomial, equilateral_evaluation_norm,
    equilateralPair_pos alpha (by linarith only [alpha_bounds.1])] at h
  exact h

end Tridisk
