import Tridisk.Foundations.DiskInequality

/-! The operator-coefficient form of the finite positive kernel bound. -/

namespace Tridisk

open scoped InnerProductSpace

theorem norm_adjoint_mul_sum_of_adjoint_sum {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (s : Finset ι)
    (B A : ι → Operator E) (L C : ℝ)
    (hB : ∑ j ∈ s, star (B j) * B j = (L : ℂ) • (1 : Operator E))
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hA : ∀ j ∈ s, ‖A j‖ ≤ C) :
    ‖∑ j ∈ s, star (B j) * A j * B j‖ ≤ C * L := by
  have hsc (x : E) (hx : ‖x‖ = 1) : ∑ j ∈ s, ‖B j x‖ ^ 2 = L := by
    have hself (w : E) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    have h := congrArg (fun A : Operator E => (⟪x, A x⟫_ℂ).re) hB
    simp only [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hself,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
      Complex.re_ofReal_mul, hx, one_pow, mul_one] at h
    exact h
  apply norm_le_of_unit_corners _ (mul_nonneg hC hL)
  intro x y hx hy
  have hcross : ∑ j ∈ s, ‖B j y‖ * ‖B j x‖ ≤ L := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hL).mp
    calc
      (∑ j ∈ s, ‖B j y‖ * ‖B j x‖) ^ 2 ≤
          (∑ j ∈ s, ‖B j y‖ ^ 2) * (∑ j ∈ s, ‖B j x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = L ^ 2 := by rw [hsc y hy, hsc x hx, pow_two]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, inner_sum, ContinuousLinearMap.adjoint_inner_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j ∈ s, ‖⟪B j y, A j (B j x)⟫_ℂ‖ ≤
        ∑ j ∈ s, C * (‖B j y‖ * ‖B j x‖) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        ‖⟪B j y, A j (B j x)⟫_ℂ‖ ≤ ‖B j y‖ * ‖A j (B j x)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖B j y‖ * (‖A j‖ * ‖B j x‖) :=
          mul_le_mul_of_nonneg_left ((A j).le_opNorm _) (norm_nonneg _)
        _ = ‖A j‖ * (‖B j y‖ * ‖B j x‖) := by ring
        _ ≤ C * (‖B j y‖ * ‖B j x‖) :=
          mul_le_mul_of_nonneg_right (hA j hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * ∑ j ∈ s, ‖B j y‖ * ‖B j x‖ := (Finset.mul_sum ..).symm
    _ ≤ C * L := mul_le_mul_of_nonneg_left hcross hC

end Tridisk
