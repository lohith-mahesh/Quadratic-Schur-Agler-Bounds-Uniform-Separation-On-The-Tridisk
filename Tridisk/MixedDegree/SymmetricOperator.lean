import Tridisk.Foundations.Norms
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Operator corner bounds for the mean and the three deviations. -/

namespace Tridisk

open scoped InnerProductSpace ComplexConjugate

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def meanThree {V : Type*} [AddCommGroup V] [Module ℂ V] (u v w : V) : V :=
  (1 / 3 : ℂ) • (u + v + w)

omit [CompleteSpace E] in
private theorem sq_norm_mean_variance (u v w : E) :
    let s := meanThree u v w
    ‖u - s‖ ^ 2 + ‖v - s‖ ^ 2 + ‖w - s‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 - 3 * ‖s‖ ^ 2 := by
  dsimp only
  set s := meanThree u v w
  have he : u + v + w = (3 : ℂ) • s := by
    simp only [s, meanThree, smul_smul]
    norm_num
  have hi : ⟪u, s⟫_ℂ + ⟪v, s⟫_ℂ + ⟪w, s⟫_ℂ = (3 : ℂ) * (‖s‖ : ℂ) ^ 2 := by
    rw [← inner_add_left, ← inner_add_left, he, inner_smul_left, inner_self_eq_norm_sq_to_K]
    rw [map_ofNat]
    rfl
  have hr := congrArg Complex.re hi
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im] at hr
  norm_num at hr
  change _ = 3 * (Complex.ofReal ‖s‖ ^ 2).re at hr
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hr
  simp only [norm_sub_sq (𝕜 := ℂ)]
  change ‖u‖ ^ 2 - 2 * (⟪u, s⟫_ℂ).re + ‖s‖ ^ 2 +
    (‖v‖ ^ 2 - 2 * (⟪v, s⟫_ℂ).re + ‖s‖ ^ 2) +
    (‖w‖ ^ 2 - 2 * (⟪w, s⟫_ℂ).re + ‖s‖ ^ 2) =
    ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 - 3 * ‖s‖ ^ 2
  linarith only [hr]

omit [CompleteSpace E] in
private theorem norm_le_one_meanThree (A B C : Operator E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖meanThree A B C‖ ≤ 1 := by
  rw [meanThree, norm_smul, norm_div]
  have h : ‖A + B + C‖ ≤ 3 := by
    linarith only [norm_add_le (A + B) C, norm_add_le A B, hA, hB, hC]
  norm_num
  linarith only [h]

omit [CompleteSpace E] in
private theorem opNorm_le_of_unit_inner (S : Operator E) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ‖⟪v, S u⟫_ℂ‖ ≤ R) :
    ‖S‖ ≤ R := by
  apply S.opNorm_le_bound' hR
  intro u hu
  by_cases hv : ‖S u‖ = 0
  · rw [hv]; positivity
  let x : ℂ := (‖u‖ : ℂ)⁻¹
  let y : ℂ := (‖S u‖ : ℂ)⁻¹
  have hx : ‖x‖ = ‖u‖⁻¹ := by simp [x, norm_inv, Complex.norm_real, abs_of_nonneg (norm_nonneg _)]
  have hy : ‖y‖ = ‖S u‖⁻¹ := by simp [y, norm_inv, Complex.norm_real, abs_of_nonneg (norm_nonneg _)]
  have H := h (x • u) (y • S u)
    (by rw [norm_smul, hx, inv_mul_cancel₀ hu])
    (by rw [norm_smul, hy, inv_mul_cancel₀ hv])
  rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_mul, Complex.norm_conj, hx, hy, norm_pow] at H
  change ‖S u‖⁻¹ * (‖u‖⁻¹ * ‖Complex.ofReal ‖S u‖‖ ^ 2) ≤ R at H
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at H
  apply (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg u) hu.symm)).1
  convert H using 1
  field_simp
  ring

private theorem inner_mul_mul_bound (V : Operator E) (u v : E) :
    ‖⟪v, (V * V) u⟫_ℂ‖ ≤ ‖ContinuousLinearMap.adjoint V v‖ * ‖V u‖ := by
  rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact norm_inner_le_norm _ _

private theorem defect_sum (A B C : Operator E) (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    let s := meanThree A B C
    let xs := (‖s u‖ ^ 2 + ‖ContinuousLinearMap.adjoint s v‖ ^ 2) / 2
    ‖⟪v, ((A - s) * (A - s) + (B - s) * (B - s) + (C - s) * (C - s)) u⟫_ℂ‖ ≤
      3 * (1 - xs) := by
  let s := meanThree A B C
  let x := ‖s u‖
  let y := ‖ContinuousLinearMap.adjoint s v‖
  let f (V : Operator E) := ‖(V - s) u‖
  let g (V : Operator E) := ‖ContinuousLinearMap.adjoint (V - s) v‖
  change ‖⟪v, ((A - s) * (A - s) + (B - s) * (B - s) + (C - s) * (C - s)) u⟫_ℂ‖ ≤
    3 * (1 - (x ^ 2 + y ^ 2) / 2)
  have hup (W : Operator E) (hw : ‖W‖ ≤ 1) (z : E) (hz : ‖z‖ = 1) :
      ‖W z‖ ^ 2 ≤ 1 := by
    have h := W.le_of_opNorm_le hw z
    rw [hz, one_mul] at h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + ‖W z‖ by positivity)]
  have hvarF : f A ^ 2 + f B ^ 2 + f C ^ 2 ≤ 3 * (1 - x ^ 2) := by
    have h := sq_norm_mean_variance (A u) (B u) (C u)
    simp only [f, x, s, meanThree, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply] at h ⊢
    linarith only [h, hup A hA u hu, hup B hB u hu, hup C hC u hu]
  have hvarG : g A ^ 2 + g B ^ 2 + g C ^ 2 ≤ 3 * (1 - y ^ 2) := by
    have h := sq_norm_mean_variance (ContinuousLinearMap.adjoint A v)
      (ContinuousLinearMap.adjoint B v) (ContinuousLinearMap.adjoint C v)
    simp only [g, y, s, meanThree, map_sub, map_add, map_smulₛₗ,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_div] at h ⊢
    norm_num [map_ofNat] at h ⊢
    have H (W : Operator E) (hw : ‖W‖ ≤ 1) :
        ‖ContinuousLinearMap.adjoint W v‖ ^ 2 ≤ 1 := by
      apply hup _ _ v hv
      simpa only [LinearIsometryEquiv.norm_map] using hw
    linarith only [h, H A hA, H B hB, H C hC]
  simp only [ContinuousLinearMap.add_apply, inner_add_right]
  have H (V : Operator E) :
      ‖⟪v, ((V - s) * (V - s)) u⟫_ℂ‖ ≤ g V * f V :=
    inner_mul_mul_bound _ _ _
  have Hadd := add_le_add (add_le_add (H A) (H B)) (H C)
  exact (norm_add_le _ _).trans (((add_le_add_right (norm_add_le _ _) _).trans Hadd).trans
    (by nlinarith only [hvarF, hvarG, sq_nonneg (f A - g A), sq_nonneg (f B - g B),
      sq_nonneg (f C - g C)]))

theorem mean_deviation_operator_bound (A B C : Operator E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1)
    (a b ell : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      3 * ‖a‖ + (3 * ‖b‖ - 3 * ‖a‖) * t ^ 2 + 3 * ‖ell‖ * t ≤ R) :
    let s := meanThree A B C
    ‖a • ((A - s) * (A - s) + (B - s) * (B - s) + (C - s) * (C - s)) +
      (3 * b) • (s * s) + (3 * ell) • s‖ ≤ R := by
  let s := meanThree A B C
  apply opNorm_le_of_unit_inner _ hR
  intro u v hu hv
  let x := ‖s u‖
  let y := ‖ContinuousLinearMap.adjoint s v‖
  let t := Real.sqrt ((x ^ 2 + y ^ 2) / 2)
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t ^ 2 = (x ^ 2 + y ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hs := norm_le_one_meanThree A B C hA hB hC
  have hx1 : x ≤ 1 := by
    simpa [x, hu] using s.le_of_opNorm_le hs u
  have hy1 : y ≤ 1 := by
    have hs' : ‖ContinuousLinearMap.adjoint s‖ ≤ 1 := by
      simpa only [LinearIsometryEquiv.norm_map] using hs
    simpa [y, hv] using (ContinuousLinearMap.adjoint s).le_of_opNorm_le hs' v
  have ht1 : t ≤ 1 := by
    nlinarith only [htSq, ht0, mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1 + x by positivity),
      mul_nonneg (sub_nonneg.mpr hy1) (show 0 ≤ 1 + y by positivity)]
  have hxy : y * x ≤ t ^ 2 := by nlinarith only [htSq, sq_nonneg (x-y)]
  have hlinX : ‖⟪v, s u⟫_ℂ‖ ≤ x := by
    simpa [x, hv] using (norm_inner_le_norm (𝕜 := ℂ) v (s u))
  have hlinY : ‖⟪v, s u⟫_ℂ‖ ≤ y := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simpa [y, hu] using (norm_inner_le_norm (𝕜 := ℂ) (ContinuousLinearMap.adjoint s v) u)
  have hlin : ‖⟪v, s u⟫_ℂ‖ ≤ t := by
    have hl0 : 0 ≤ ‖⟪v, s u⟫_ℂ‖ := norm_nonneg _
    nlinarith only [ht0, htSq,
      mul_nonneg (sub_nonneg.mpr hlinX) (show 0 ≤ x + ‖⟪v,s u⟫_ℂ‖ by positivity),
      mul_nonneg (sub_nonneg.mpr hlinY) (show 0 ≤ y + ‖⟪v,s u⟫_ℂ‖ by positivity)]
  have HD := defect_sum A B C u v hu hv hA hB hC
  change ‖⟪v, ((A - s) * (A - s) + (B - s) * (B - s) + (C - s) * (C - s)) u⟫_ℂ‖ ≤
      3 * (1 - (x ^ 2 + y ^ 2) / 2) at HD
  rw [← htSq] at HD
  have HB := (inner_mul_mul_bound s u v).trans hxy
  change ‖⟪v, (a • ((A - s) * (A - s) + (B - s) * (B - s) + (C - s) * (C - s)) +
      (3 * b) • (s * s) + (3 * ell) • s) u⟫_ℂ‖ ≤ R
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right]
  apply (norm_add_le _ _).trans
  apply ((add_le_add_right (norm_add_le _ _) _)).trans
  simp only [norm_mul, Complex.norm_ofNat]
  have M := add_le_add (add_le_add (mul_le_mul_of_nonneg_left HD (norm_nonneg a))
    (mul_le_mul_of_nonneg_left HB (by positivity : 0 ≤ 3 * ‖b‖)))
    (mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 3 * ‖ell‖))
  simp only [ContinuousLinearMap.add_apply, inner_add_right] at M
  exact M.trans (by linarith only [h t ht0 ht1])

end
end Tridisk
