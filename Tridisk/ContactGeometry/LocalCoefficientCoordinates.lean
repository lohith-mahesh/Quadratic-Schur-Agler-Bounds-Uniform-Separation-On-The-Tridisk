import Tridisk.ContactGeometry.LocalChartDistance

/-! The coefficient-chart rigidity statement for a polynomial written
by its constant, linear, and quadratic parts. Mixed entries in a
symmetric matrix contribute twice to the ordinary coefficient. -/

namespace Tridisk.ContactGeometry

open MvPolynomial
open scoped ENNReal

noncomputable def equilateralDifference (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 17 → ℝ :=
  ![c.re,(l 0).re,(l 1).re,(l 2).re,
    (A 0 0).re-alpha,(A 1 1).re-alpha,(A 2 2).re-alpha,
    2*(A 0 1).re+2,2*(A 0 2).re+2,2*(A 1 2).re+2,
    c.im,(l 0).im,(l 1).im,(l 2).im,2*(A 0 1).im,2*(A 0 2).im,2*(A 1 2).im]

theorem equilateralDifference_coeff (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hR : ∀ i, (A i i).im = 0) :
    chartCoefficient (equilateralDifference c l A) =
      ![c,l 0,l 1,l 2,A 0 0-alpha,A 1 1-alpha,A 2 2-alpha,
        2*A 0 1+2,2*A 0 2+2,2*A 1 2+2] := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [chartCoefficient,equilateralDifference,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,hR]

theorem equilateralDifference_quadratic (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (hR : ∀ i, (A i i).im = 0) :
    equilateralPolynomial+chartQuadratic (equilateralDifference c l A) = quadraticPolynomial A := by
  have h (i j : Fin 3) : A j i = A i j := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hA
    exact he
  apply polynomial_eq_of_torus_eval_eq
  intro z
  simp [equilateralPolynomial,chartQuadratic,equilateralDifference_coeff c l A hR,
    eval_quadraticPolynomial,Fin.sum_univ_three,symmetricCoefficients,h 0 1,h 0 2,h 1 2]
  ring

theorem equilateralDifference_polynomial (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hR : ∀ i, (A i i).im = 0) :
    equilateralPolynomial+contactPolynomial (equilateralDifference c l A) =
      C c+linearComponent l+quadraticPolynomial A := by
  rw [chart_parts,equilateralDifference_coeff c l A hR]
  have hl : chartLinear (equilateralDifference c l A) = linearComponent l := by
    unfold chartLinear
    rw [equilateralDifference_coeff c l A hR]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hl]
  simp only [Matrix.cons_val_zero]
  rw [← equilateralDifference_quadratic c l A hA hR]
  abel

end Tridisk.ContactGeometry
