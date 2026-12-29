import Tridisk.Foundations.Constants
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-! The finite Gram computation behind the equilateral quadratic witness. -/

namespace Tridisk


noncomputable def equilateralVector : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-(1 / 2), Real.sqrt 3 / 2], ![-(1 / 2), -(Real.sqrt 3 / 2)]]

noncomputable def equilateralGram (i j : Fin 3) : ℝ :=
  ∑ k, equilateralVector i k * equilateralVector j k

theorem equilateralGram_entry (i j : Fin 3) :
    equilateralGram i j = if i = j then 1 else -(1 / 2) := by
  have h : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [equilateralGram, equilateralVector, Fin.sum_univ_two] <;>
    nlinarith only [h]

/-- Pair the symmetric coefficient matrix with the real Gram. -/
noncomputable def equilateralPair (a b : ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then a else b) * (equilateralGram i j : ℂ)

theorem equilateralPair_eq (a b : ℂ) : equilateralPair a b = 3 * (a - b) := by
  simp [equilateralPair, equilateralGram_entry, Fin.sum_univ_three]
  ring

theorem equilateralPair_pos (a : ℝ) (ha : -1 < a) :
    ‖equilateralPair (a : ℂ) (-1)‖ = 3 * (a + 1) := by
  rw [equilateralPair_eq]
  rw [show (3 : ℂ) * ((a : ℂ) - -1) = ((3 * (a + 1) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

end Tridisk
