import Tridisk.Foundations.QuadraticRealization
import Tridisk.Foundations.Constants

/-! The free homogeneous family of Proposition 9.2 and an exact
operator corner on the manuscript's planar Varopoulos tuple. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ENNReal

noncomputable def freeMatrix (d : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![167 / 1000, -407 / 2000, -407 / 2000, 0],
    ![-407 / 2000, 111 / 1000, -225 / 2000, 180 / 2000],
    ![-407 / 2000, -225 / 2000, 111 / 1000, -180 / 2000],
    ![0, 180 / 2000, -180 / 2000, d / 1000]]

theorem freeMatrix_symmetric (d : ℝ) (i j : Fin 4) : freeMatrix d i j = freeMatrix d j i := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def freeFamily (d : ℝ) : Polynomial 4 :=
  quadraticPolynomial (fun i j => (freeMatrix d i j : ℂ))

theorem eval_freeFamily (d : ℝ) (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (freeFamily d) =
      ((167 : ℂ) * z 0 ^ 2 - 407 * z 0 * (z 1 + z 2) +
       111 * (z 1 ^ 2 + z 2 ^ 2) + (d : ℂ) * z 3 ^ 2 -
       225 * z 1 * z 2 + 180 * (z 1 - z 2) * z 3) / 1000 := by
  rw [freeFamily, eval_quadraticPolynomial]
  simp [freeMatrix, Fin.sum_univ_succ]
  ring

noncomputable def planarWitness : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![-1 / 2, (Real.sqrt 3 : ℂ) / 2],
    ![-1 / 2, -(Real.sqrt 3 : ℂ) / 2], ![0, 1]]

theorem planarWitness_subunit (i : Fin 4) : ∑ j, ‖planarWitness i j‖ ^ 2 ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> norm_num [planarWitness, Fin.sum_univ_two, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] <;>
    nlinarith only [hs]

theorem planarWitness_corner (d : ℝ) :
    quadraticPairing (fun i j => (freeMatrix d i j : ℂ)) planarWitness =
      (((1817 / 2 + d + 180 * Real.sqrt 3) / 1000 : ℝ) : ℂ) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [quadraticPairing, freeMatrix, planarWitness, Fin.sum_univ_succ]
  linear_combination (447 / 4000 : ℂ) * hs

theorem freeFamily_operator_lower (d : ℝ) :
    ENNReal.ofReal ((1817 / 2 + d + 180 * Real.sqrt 3) / 1000) ≤
      schurAglerNorm (freeFamily d) := by
  have h := quadraticPairing_le_schurAglerNorm
    (fun i j => (freeMatrix d i j : ℂ)) planarWitness planarWitness_subunit
  rw [planarWitness_corner, Complex.norm_real] at h
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h

end Tridisk.FreeCoordinate
