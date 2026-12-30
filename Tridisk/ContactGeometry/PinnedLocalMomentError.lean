import Tridisk.ContactGeometry.PinnedEquilateralCorner
import Tridisk.ContactGeometry.LocalCoefficientError
import Tridisk.ContactGeometry.LocalChartCoefficients

/-! A coefficient-norm bound for the error of a pinned corner relative
to its equilateral supporting moments. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset Tridisk.FiniteMoments
open scoped InnerProductSpace

theorem linear_chart_moment_error (F : Polynomial 3 →ₗ[ℂ] ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hlin : ∀ i : Fin 3, ‖F (X i)‖ ≤ 46*r)
    (hquad : ∀ i j : Fin 3, ‖F (X i*X j) - (if i=j then (1 : ℂ) else -1/2)‖ ≤ 14*r)
    (a : Fin 17 → ℝ) :
    ‖F (contactPolynomial a) - chartCoefficient a 0*F 1 - modelChartValue a‖ ≤
      100*Real.sqrt (∑ j, (a j)^2)*r := by
  let e : Fin 9 → ℂ := fun j => F (contactMonomial j.succ) - modelMoment j
  have he (j : Fin 9) : ‖e j‖ ≤ (if j.val < 3 then 46 else 14)*r := by
    fin_cases j <;> simp [e, modelMoment, contactMonomial, Nat.reduceLT]
    · exact hlin 0
    · exact hlin 1
    · exact hlin 2
    · simpa using hquad 0 0
    · simpa using hquad 1 1
    · simpa using hquad 2 2
    · simpa using hquad 0 1
    · simpa using hquad 0 2
    · simpa using hquad 1 2
  have h := coefficient_moment_error (fun j => chartCoefficient a j.succ) e hr he
  rw [contactPolynomial_eq_coeff_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Fin.sum_univ_succ, show contactMonomial (0 : Fin 10) = 1 from rfl, add_sub_cancel_left,
    modelChartValue, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine h.trans ?_
  have hE := chart_coefficient_sum_sq a
  rw [Fin.sum_univ_succ] at hE
  have hE' : ∑ i : Fin 9, ‖chartCoefficient a i.succ‖^2 ≤ ∑ j : Fin 17, (a j)^2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hE
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE') (by norm_num)) hr

theorem pinned_chart_moment_error {G : Gram 3 2} (hG : IsPinnedGram G)
    (y : GramHilbert hG.posSemidef) (hy : ‖y‖ = 1) (a : Fin 17 → ℝ) :
    let δ := 3*(alpha+1) - (⟪y, pinnedMomentVector hG equilateralPolynomial⟫_ℂ).re
    let ε := Real.sqrt (∑ j, (a j)^2)
    ‖⟪y,pinnedMomentVector hG (contactPolynomial a)⟫_ℂ -
      chartCoefficient a 0*⟪y,pinnedMomentVector hG 1⟫_ℂ -
      modelChartValue a‖ ≤ 100*ε*Real.sqrt δ := by
  let F : Polynomial 3 →ₗ[ℂ] ℂ :=
    (innerSL ℂ y).toLinearMap.comp (polynomialMomentLinear hG.posSemidef)
  obtain ⟨hδ,hlin,hquad⟩ := pinned_equilateral_corner_stability hG y hy
  exact linear_chart_moment_error F (Real.sqrt_nonneg _) hlin hquad a

end Tridisk.ContactGeometry
