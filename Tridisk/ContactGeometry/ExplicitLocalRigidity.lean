import Tridisk.ContactGeometry.ExplicitKernelBudget
import Tridisk.ContactGeometry.ExplicitLocalRigidityEndpoint
import Tridisk.ContactGeometry.LocalExplicitUpperReduction
import Tridisk.ContactGeometry.LocalCoefficientCoordinates
import Tridisk.ContactGeometry.LocalRigidityScaling

/-! The explicit local rigidity radius of the gauged real-square chart
and its symmetric-matrix coordinate formulation. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset Tridisk.FiniteMoments Tridisk.Certificates.ContactMinor
open scoped ENNReal

private theorem explicit_chart_close_from_moments
    (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (hg : (modelChartValue a).re = 0)
    (ha : 0 < chartDistance a) (hs : chartDistance a ≤ 1/4000)
    (hA : ∀ i, chartSquares a i = k i+e i)
    (hB : chartMixedRe a = kernelMixed (Real.sqrt 13) k)
    (hZ : ∑ i,e i = 0)
    (hE : Real.sqrt (∑ i,(e i)^2) ≤ 16*((polydiskNorm
      (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize))
    (hCorr : chartDistance (a-chartVector (Real.sqrt 13) k) ≤
      (88/5)*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize))
    (hMoments :
      let ε := chartDistance a
      let p := equilateralPolynomial+contactPolynomial a
      let δ := (polydiskNorm p).toReal-equilateralSize
      let s := Real.sqrt (centerEnergy k)
      ∃ d, 0 ≤ d ∧
        d+(gamma-1)*δ ≤ (Real.sqrt 482*ε)*Real.sqrt d ∧
        (1-9*ε)*d+(gamma-1)*δ ≤ (10*ε+88*δ)*Real.sqrt d ∧
        (1-9*ε)*d+(gamma-1)*δ ≤ (20*s+148*δ)*Real.sqrt d ∧
        (pinnedNorm 2 p).toReal ≤
          (pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) k))).toReal+
            ‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d) :
    (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal <
      gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  let ε := chartDistance a
  let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
  let s := Real.sqrt (centerEnergy k)
  let σ := 20*s/ε
  have hδ₀ : 0 ≤ δ := by
    have h := local_chart_lower hg
    dsimp [δ]
    linarith only [h,norm_nonneg (chartCoefficient a 0)]
  have hK := (explicit_kernel_budget a k e hA hB).trans (add_le_add_left hE _)
  change 20*s ≤ ε+16*δ at hK
  have hK' : 20*s ≤ ε+(33/2)*δ := hK.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 33/2) hδ₀) _)
  have hG : (231/1000 : ℝ) ≤ gamma-1 := by linarith only [gamma_bounds.1]
  obtain ⟨d,hd,hR₂,hR₃c,hR₃f,hR₄⟩ := hMoments
  let r := Real.sqrt d
  have hr : 0 ≤ r := Real.sqrt_nonneg d
  have hd' : r^2 = d := Real.sq_sqrt hd
  obtain ⟨hS,hσ₀,hσ₁,hδ',hr'⟩ := local_rigidity_bootstrap_scaling ε δ s r (gamma-1)
    ha hs hδ₀ (Real.sqrt_nonneg _) hr hG
    (by simpa only [hd'] using hR₂) (by simpa only [hd'] using hR₃c)
    (by simpa only [hd'] using hR₃f) hK'
  have hLoss := local_rigidity_correction_cost ha.le hσ₀ hδ₀ hr hδ' hr'
  rw [hd'] at hLoss
  have hOp : (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal ≤
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) k))).toReal +
        ‖chartCoefficient a 0‖+(777/4)*σ^3*ε^3+(441/4)*σ^4*ε^4 := by
    linarith only [hR₄,hLoss]
  exact pinned_chart_local_rigidity_of_explicit_reduction a k σ hg ha hs hσ₀ hσ₁
    hS hδ' hCorr (explicit_contact_cross_from_excess a k e hA hB hZ hE) hOp

/-- Strict pinned local comparison throughout the punctured closed
ordinary-coefficient ball of radius `1/4000` in the supporting gauge. -/
theorem pinned_chart_local_rigidity_one_div_4000 (a : Fin 17 → ℝ)
    (hg : (modelChartValue a).re = 0)
    (ha : 0 < chartDistance a) (hs : chartDistance a ≤ 1/4000) :
    (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal <
      gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  by_contra! hbad
  obtain ⟨k,e,hA,hB,hZ,hE,hI,hCorr⟩ := explicit_contact_remainder a hg
  apply not_lt_of_ge hbad
  exact explicit_chart_close_from_moments a k e hg ha hs hA hB hZ hE hCorr
    (pinned_explicit_R234 a k e hg hbad hA hB hE hI)

/-- The same radius for constant, linear, and symmetric quadratic matrix
data with real diagonal and real supporting gauge. -/
theorem pinned_local_rigidity_real_square_one_div_4000 (c : ℂ) (l : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (hR : ∀ i, (A i i).im = 0)
    (hg : (supportingFunctional (quadraticPolynomial A)).re = equilateralSize)
    (hD : 0 < chartDistance (equilateralDifference c l A))
    (hsmall : chartDistance (equilateralDifference c l A) ≤ 1/4000) :
    let p := C c+linearComponent l+quadraticPolynomial A
    (pinnedNorm 2 p).toReal < gamma*(polydiskNorm p).toReal := by
  let a := equilateralDifference c l A
  have he : equilateralPolynomial+chartQuadratic a = quadraticPolynomial A :=
    equilateralDifference_quadratic c l A hA hR
  have hz : (supportingFunctional (chartQuadratic a)).re = 0 := by
    rw [← he,supportingFunctional_add,supportingFunctional_norming,Complex.add_re,
      Complex.ofReal_re] at hg
    linarith only [hg]
  have href : (modelChartValue a).re = 0 := by
    rw [← chart_quadratic_functional,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,hz,
      mul_zero,zero_mul,sub_zero]
  simpa only [a,equilateralDifference_polynomial c l A hA hR] using
    pinned_chart_local_rigidity_one_div_4000 a href hD hsmall

end Tridisk.ContactGeometry
