import Tridisk.ContactGeometry.PolynomialContactChart
import Tridisk.ContactGeometry.ContactVariation
import Tridisk.ContactGeometry.LocalDiagonalDual
import Tridisk.ContactGeometry.LocalVariationConstants
import Tridisk.FiniteMoments.PinnedCorners
import Tridisk.Homogeneous.EquilateralPolynomial
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! The centered diagonal certificate applied to the actual contact-kernel
polynomial, with ordinary monomial coefficients. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset
open scoped ENNReal

noncomputable def centerMixed (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  contactSlope (Real.sqrt 13)*(a i-squareMean a)

theorem centerMixed_sum (a : Fin 3 → ℝ) : ∑ i, centerMixed a i = 0 := by
  simp only [centerMixed, ← mul_sum, centered_sum, mul_zero]

theorem contactChi_mul_contactSlope :
    contactChi (Real.sqrt 13)*contactSlope (Real.sqrt 13) = 1 := by
  have h₁ : (25*Real.sqrt 13-86 : ℝ) ≠ 0 := ne_of_gt (by linarith [sqrtThirteen_bounds.1])
  have h₂ : (29+17*Real.sqrt 13 : ℝ) ≠ 0 := by positivity
  unfold contactChi contactSlope
  field_simp [h₁, h₂]
  ring

theorem centerMixed_diag (a : Fin 3 → ℝ) (i : Fin 3) :
    contactChi (Real.sqrt 13)*centerMixed a i = a i-squareMean a := by
  rw [centerMixed, ← mul_assoc, contactChi_mul_contactSlope, one_mul]

theorem kernel_polynomial_matrix (a : Fin 3 → ℝ) :
    equilateralPolynomial + contactPolynomial (chartVector (Real.sqrt 13) a) =
      quadraticPolynomial (fun i j =>
        (centeredContactMatrix (alpha+1) (squareMean a) (contactChi (Real.sqrt 13))
          (centerMixed a) i j : ℂ)) := by
  let A := centeredContactMatrix (alpha+1) (squareMean a) (contactChi (Real.sqrt 13)) (centerMixed a)
  let B := squareMean a
  let b := centerMixed a
  have hdiag (i : Fin 3) : A i i = alpha+a i := by
    change ((if i=i then alpha+1+(contactChi (Real.sqrt 13)+2)*b i else 0) -
      (1-B) - b i - b i) = _
    rw [if_pos rfl]
    have h := centerMixed_diag a i
    change contactChi (Real.sqrt 13)*b i = a i-B at h
    calc
      _ = alpha+B+contactChi (Real.sqrt 13)*b i := by ring
      _ = _ := by rw [h]; ring
  have hoff (i j k : Fin 3) (hij : i ≠ j) (hx : b i+b j+b k = 0) :
      A i j = -1+B+b k := by
    change (if i = j then alpha+1+(contactChi (Real.sqrt 13)+2)*b i else 0) - (1-B) - b i - b j = _
    rw [if_neg hij]
    linarith
  have ht : b 0+b 1+b 2 = 0 := by simpa [b, Fin.sum_univ_three] using centerMixed_sum a
  have h01 : A 0 1 = -1+B+b 2 := hoff 0 1 2 (by decide) ht
  have h10 : A 1 0 = -1+B+b 2 := hoff 1 0 2 (by decide) (by linarith)
  have h02 : A 0 2 = -1+B+b 1 := hoff 0 2 1 (by decide) (by linarith)
  have h20 : A 2 0 = -1+B+b 1 := hoff 2 0 1 (by decide) (by linarith)
  have h12 : A 1 2 = -1+B+b 0 := hoff 1 2 0 (by decide) (by linarith)
  have h21 : A 2 1 = -1+B+b 0 := hoff 2 1 0 (by decide) (by linarith)
  apply polynomial_eq_of_torus_eval_eq
  intro z
  change eval z.val (equilateralPolynomial + contactPolynomial _) = eval z.val (quadraticPolynomial (fun i j => (A i j : ℂ)))
  simp [equilateralPolynomial, eval_quadraticPolynomial, Fin.sum_univ_three,
    symmetricCoefficients, hdiag, h01, h02, h10, h12, h20, h21,
    contactPolynomial, contactPolynomialBasis, contactMonomial, Fin.sum_univ_succ, chartVector,
    kernelMixed, centerMixed, b, B]
  ring

theorem kernel_polynomial_pinned_upper (a : Fin 3 → ℝ) (hB : |squareMean a| ≤ 1/1000)
    (hb : ∀ i, |centerMixed a i| ≤ 1/1000)
    (hv : (∑ i, centerMixed a i ^ 2) ≤ (1/1000 : ℝ)) :
    FiniteMoments.pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) a)) ≤
      ENNReal.ofReal (3*(alpha+1) + 3*(∑ i, centerMixed a i ^ 2)/(1-squareMean a)) := by
  rw [kernel_polynomial_matrix]
  obtain ⟨G,hG,h⟩ := FiniteMoments.pinnedNorm_attains 2
    (quadraticPolynomial (fun i j =>
      (centeredContactMatrix (alpha+1) (squareMean a) (contactChi (Real.sqrt 13)) (centerMixed a) i j : ℂ)))
  rw [h]
  apply (FiniteMoments.pinnedMomentVector_quadratic_le hG _).trans
  exact centered_contact_operator_bound (centerMixed a) (by linarith [alpha_bounds.1])
    hB (abs_le.mpr ⟨contactChi_bounds.1, contactChi_bounds.2.trans (by norm_num)⟩)
    hb hv (centerMixed_sum a)

end Tridisk.ContactGeometry
