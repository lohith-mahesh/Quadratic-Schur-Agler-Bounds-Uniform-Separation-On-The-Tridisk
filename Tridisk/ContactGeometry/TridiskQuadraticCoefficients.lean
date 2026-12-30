import Tridisk.ContactGeometry.CenteredQuadratic
import Tridisk.Foundations.TorusCoefficientBound
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! The ten ordinary monomials of a tridisk quadratic, with each
coefficient compared to the original scalar norm. -/

namespace Tridisk.ContactGeometry

open MvPolynomial

def tridiskQuadraticExponent : Fin 10 → Fin 3 → ℕ :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![2,0,0], ![0,2,0], ![0,0,2],
    ![1,1,0], ![1,0,1], ![0,1,1]]

theorem tridiskQuadraticExponent_injective : Function.Injective tridiskQuadraticExponent := by
  decide

theorem tridiskQuadraticExponent_le_two (i : Fin 10) (j : Fin 3) :
    tridiskQuadraticExponent i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> decide

noncomputable def ordinaryCenteredCoefficients (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) :
    Fin 10 → ℂ :=
  ![1 - (∑ i, b i) + (∑ i, ∑ j, A i j),
    b 0 - (∑ j, (A 0 j + A j 0)),
    b 1 - (∑ j, (A 1 j + A j 1)),
    b 2 - (∑ j, (A 2 j + A j 2)), A 0 0, A 1 1, A 2 2,
    A 0 1 + A 1 0, A 0 2 + A 2 0, A 1 2 + A 2 1]

theorem eval_centeredQuadratic_ordinary (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (z : Fin 3 → ℂ) :
    eval z (centeredQuadratic b A) =
      ∑ k, ordinaryCenteredCoefficients b A k * ∏ j, z j ^ tridiskQuadraticExponent k j := by
  rw [eval_centeredQuadratic]
  simp [ordinaryCenteredCoefficients, tridiskQuadraticExponent,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem centeredQuadratic_ordinary (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) :
    centeredQuadratic b A = ∑ k, monomial (Finsupp.equivFunOnFinite.symm
      (tridiskQuadraticExponent k)) (ordinaryCenteredCoefficients b A k) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_centeredQuadratic_ordinary]
  simp only [map_sum, eval_monomial]
  simp_rw [Finsupp.prod_fintype _ (fun n (e : ℕ) => z n ^ e) (fun _ => pow_zero _)] <;> rfl

theorem ordinaryCenteredCoefficients_norm_le_of_torus_bound
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    ∀ k : Fin 10, ‖ordinaryCenteredCoefficients b A k‖ ≤ 1 := by
  classical
  intro k
  let e (k : Fin 10) := Finsupp.equivFunOnFinite.symm (tridiskQuadraticExponent k)
  have he : Function.Injective e := Finsupp.equivFunOnFinite.symm.injective.comp
    tridiskQuadraticExponent_injective
  have hc := coefficient_norm_le_of_torus_bound (centeredQuadratic b A) (e k) zero_le_one h
  rw [centeredQuadratic_ordinary, coeff_sum] at hc
  change ‖∑ j, coeff (e k) (monomial (e j) (ordinaryCenteredCoefficients b A j))‖ ≤ 1 at hc
  simpa only [coeff_monomial, he.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hc

end Tridisk.ContactGeometry

