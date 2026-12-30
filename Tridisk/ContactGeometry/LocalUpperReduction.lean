import Tridisk.ContactGeometry.LocalContactAverage
import Tridisk.ContactGeometry.LocalScalars
import Tridisk.ContactGeometry.LocalChartDistance
import Tridisk.ContactGeometry.PinnedLocalMomentError
import Tridisk.FiniteMoments.PinnedNormingCorner
import Tridisk.FiniteMoments.PinnedNormAlgebra

/-! Under a failure of the local bound, the chart is quadratic-close
to the contact kernel. The maximizing pinned corner differs from the
kernel quadratic's norm by at most the constant and a cubic error. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial Tridisk.FiniteMoments Tridisk.Certificates.ContactMinor
open scoped Matrix ENNReal InnerProductSpace

private theorem kernel_model_zero (k : Fin 17 → ℝ) (hk : contactMatrix *ᵥ k = 0) :
    modelChartValue k = 0 := by
  rw [(full_contact_kernel k).1 hk, modelChartValue_six]
  simp [chartVector, chartCoefficient, kernelMixed, squareMean]
  ring

private theorem kernel_constant_zero (k : Fin 17 → ℝ) (hk : contactMatrix *ᵥ k = 0) :
    chartCoefficient k 0 = 0 := by
  rw [(full_contact_kernel k).1 hk]
  simp [chartCoefficient, chartVector]

theorem local_upper_reduction (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0)
    (hbad : gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal ≤
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal) :
    ∃ k e : Fin 17 → ℝ, a = k+e ∧ contactMatrix *ᵥ k = 0 ∧
      chartDistance e ≤ 30000000*(chartDistance a)^2 ∧
      (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize ≤
        12000*(chartDistance a)^2 ∧
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal ≤
        (pinnedNorm 2 (equilateralPolynomial+contactPolynomial k)).toReal +
          ‖chartCoefficient a 0‖ + 300000000000*(chartDistance a)^3 := by
  let p := equilateralPolynomial+contactPolynomial a
  let T := (polydiskNorm p).toReal
  let B := (pinnedNorm 2 p).toReal
  let ε := chartDistance a
  have hT : equilateralSize+‖chartCoefficient a 0‖ ≤ T := local_chart_lower ha
  have hp : pinnedNorm 2 p ≠ 0 := by
    intro h
    have hz : B = 0 := by simp [B,h]
    have hpos : 0 < T := by linarith [equilateralSize_pos,norm_nonneg (chartCoefficient a 0)]
    have hh := mul_pos gamma_pos hpos
    change gamma*T ≤ B at hbad
    linarith only [hbad,hh,hz]
  obtain ⟨G,hG,y,hy,hyw⟩ := exists_pinned_norming_corner 2 p hp
  let cornerEval := fun q : Polynomial 3 => ⟪y,pinnedMomentVector hG q⟫_ℂ
  let δ := 3*(alpha+1)-(cornerEval equilateralPolynomial).re
  have hδ : 0 ≤ δ := (pinned_equilateral_corner_stability hG y hy).1
  have hM : gamma*equilateralSize = 3*(alpha+1) := by
    unfold equilateralSize
    field_simp [gamma_pos.ne']
  have h_add (u v : Polynomial 3) : cornerEval (u+v) = cornerEval u+cornerEval v := by
    simp [cornerEval, inner_add_right]
  have hConst : ‖cornerEval 1‖ ≤ 1 := by
    have h1 : pinnedMomentVector hG 1 = pinnedUnit hG := by
      simpa only [map_one, one_smul] using pinnedMomentVector_C hG (1 : ℂ)
    simp only [cornerEval,h1]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans (by rw [hy,pinnedUnit_norm,one_mul])
  have hCornerBound (x : Fin 17 → ℝ) (hx : (modelChartValue x).re = 0) :
      (cornerEval (contactPolynomial x)).re ≤ ‖chartCoefficient x 0‖+100*chartDistance x*Real.sqrt δ := by
    have h := pinned_chart_moment_error hG y hy x
    change ‖cornerEval (contactPolynomial x)-chartCoefficient x 0*cornerEval 1-modelChartValue x‖ ≤ _ at h
    have hr := (Complex.re_le_norm _).trans h
    simp only [Complex.sub_re,hx,sub_zero] at hr
    have hc : (chartCoefficient x 0*cornerEval 1).re ≤ ‖chartCoefficient x 0‖ :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hConst)
    change _ ≤ 100*chartDistance x*Real.sqrt δ at hr
    linarith only [hr,hc]
  have hB : B ≤ 3*(alpha+1)-δ+‖chartCoefficient a 0‖+100*ε*Real.sqrt δ := by
    have he : B = (cornerEval equilateralPolynomial).re+(cornerEval (contactPolynomial a)).re := by
      rw [← Complex.add_re, ← h_add]
      exact hyw.symm
    rw [show 3*(alpha+1)-δ = (cornerEval equilateralPolynomial).re by dsimp [δ]; ring]
    linarith only [he,hCornerBound a ha]
  have hnorm : gamma*(T-equilateralSize) ≤ -δ+100*ε*Real.sqrt δ+‖chartCoefficient a 0‖ := by
    change gamma*T ≤ B at hbad
    nlinarith only [hB,hbad,hM]
  have hS : ‖chartCoefficient a 0‖ ≤ T-equilateralSize := by linarith only [hT]
  obtain ⟨_,hT',hδ'⟩ := local_corner_restrictions
    (by linarith [gamma_bounds.1]) (chartDistance_nonneg a) (norm_nonneg _) hδ hS hnorm
  obtain ⟨k,e,hke,hk,he⟩ := local_contact_decomposition a ha hT'
  refine ⟨k,e,hke,hk,he,hT',?_⟩
  have hmodel : (modelChartValue e).re = 0 := by
    have h := congrArg Complex.re (modelChartValue_add k e)
    rw [← hke,kernel_model_zero k hk,zero_add] at h
    exact h.symm.trans ha
  have hc : chartCoefficient e 0 = chartCoefficient a 0 := by
    rw [hke,chartCoefficient_add,kernel_constant_zero k hk,zero_add]
  have hδsqrt : Real.sqrt δ ≤ 100*ε := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (chartDistance_nonneg a))).1
    rw [Real.sq_sqrt hδ]
    nlinarith only [hδ']
  have he' : chartDistance e ≤ 30000000*ε^2 := he
  have hcubic : 100*chartDistance e*Real.sqrt δ ≤ 300000000000*ε^3 := by
    have h₁ := mul_le_mul he' hδsqrt (Real.sqrt_nonneg _) (by positivity : 0 ≤ (30000000 : ℝ)*ε^2)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 100)
    nlinarith only [h₂]
  let pk := equilateralPolynomial+contactPolynomial k
  have hpke : p = pk+contactPolynomial e := by
    change equilateralPolynomial+contactPolynomial a = _
    rw [hke,contactPolynomial_add]
    simp [pk,add_assoc]
  have hB' : B = (cornerEval pk).re+(cornerEval (contactPolynomial e)).re := by
    rw [← Complex.add_re,← h_add,← hpke]
    exact hyw.symm
  have hpk : (cornerEval pk).re ≤ (pinnedNorm 2 pk).toReal := by
    have h := ENNReal.toReal_mono (pinnedNorm_ne_top 2 pk) (pinnedMoment_le_pinnedNorm hG pk)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
      (by simpa [hy] using h))
  have herr := hCornerBound e hmodel
  rw [hc] at herr
  change B ≤ (pinnedNorm 2 pk).toReal+‖chartCoefficient a 0‖+300000000000*ε^3
  linarith only [hB',hpk,herr,hcubic]

end Tridisk.ContactGeometry
