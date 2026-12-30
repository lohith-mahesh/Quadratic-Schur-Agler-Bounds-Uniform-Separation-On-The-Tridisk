import Tridisk.ContactGeometry.RealContactChart
import Tridisk.Foundations.QuadraticPolynomial

/-! The real contact matrix acts on ordinary polynomial coefficients, with
the three square coefficients held real. No factor of two is attached to
a mixed monomial in this coordinate map. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial
open Tridisk.Certificates
open Tridisk.Certificates.ContactMinor
open scoped Matrix

noncomputable def contactMonomial : Fin 10 → Polynomial 3 :=
  ![1, X 0, X 1, X 2, X 0*X 0, X 1*X 1, X 2*X 2, X 0*X 1, X 0*X 2, X 1*X 2]

noncomputable def contactPolynomialBasis (j : Fin 17) : Polynomial 3 :=
  if hj : j.val < 10 then contactMonomial ⟨j.val,hj⟩
  else C Complex.I * contactMonomial (![0, 1, 2, 3, 7, 8, 9] (⟨j.val-10, by omega⟩ : Fin 7))

noncomputable def contactPolynomial (a : Fin 17 → ℝ) : Polynomial 3 :=
  ∑ j, C (a j : ℂ) * contactPolynomialBasis j

noncomputable def contactLocation (i : Fin 48) (j : Fin 3) : ℂ :=
  evalPair exactParameters (contact i j)

theorem eval_contactMonomial (i : Fin 48) (j : Fin 10) :
    eval (contactLocation i) (contactMonomial j) =
      evalPair exactParameters (contactPowers i j) := by
  fin_cases j <;> simp [contactMonomial, contactPowers, contactLocation, eval_mulPair, eval_pair]
  rfl

theorem eval_contactBasis (i : Fin 48) (j : Fin 17) :
    eval (contactLocation i) (contactPolynomialBasis j) =
      evalPair exactParameters (contactBasis i j) := by
  by_cases h : j.val < 10
  · simpa [contactPolynomialBasis, contactBasis, h] using eval_contactMonomial i ⟨j.val,h⟩
  · simp [contactPolynomialBasis, contactBasis, h, eval_contactMonomial, eval_mulPair, eval_pair,
      Complex.I]

theorem polynomial_contact_map (a : Fin 17 → ℝ) (i : Fin 48) :
    (contactMatrix *ᵥ a) i =
      (star (evalPair exactParameters (qStarValue i)) * eval (contactLocation i) (contactPolynomial a)).re := by
  simp only [contactMatrix, Matrix.mulVec, dotProduct, eval_contactEntry, contactPolynomial,
    map_sum, map_mul, eval_C, eval_contactBasis, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show star (evalPair exactParameters (qStarValue i)) *
      ((a j : ℂ) * evalPair exactParameters (contactBasis i j)) =
      (star (evalPair exactParameters (qStarValue i)) * evalPair exactParameters (contactBasis i j)) *
      (a j : ℂ) by ring]
  simp [Complex.mul_re]

end Tridisk.ContactGeometry
