import Tridisk.ContactGeometry.LocalOrbitEnergy
import Tridisk.ContactGeometry.LocalQuadraticDistance
import Tridisk.ContactGeometry.ScalarOrbitVariation
import Tridisk.ContactGeometry.LocalUpperReduction

/-! Quantitative pinned local rigidity in the real-square coefficient
chart. The operator and scalar comparisons use the same contact kernel. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset Tridisk.FiniteMoments Tridisk.Certificates.ContactMinor
open scoped Matrix ENNReal

private theorem chartKernel_quadratic (a : Fin 3 → ℝ) :
    chartQuadratic (chartVector (Real.sqrt 13) a) =
      contactPolynomial (chartVector (Real.sqrt 13) a) := by
  rw [chart_parts]
  simp [chartCoefficient, chartVector, chartLinear, linearComponent,Fin.sum_univ_three]

private theorem scalar_orbit_lower (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0) :
    equilateralSize^2+orbitEnergy (chartQuadratic a) ≤
      ((torusNorm (equilateralPolynomial+chartQuadratic a)).toReal)^2 := by
  let q := equilateralPolynomial+chartQuadratic a
  let T := (torusNorm q).toReal
  let x := fun i : Fin 3 × Bool => eval (orbitPoint i.1 i.2).val equilateralPolynomial
  let h := fun i : Fin 3 × Bool => eval (orbitPoint i.1 i.2).val (chartQuadratic a)
  have hfirst : ∑ i, (star (x i)*h i).re = 0 := gauge_orbit_sum_zero a ha
  have hUpper (i : Fin 3 × Bool) : ‖x i+h i‖ ≤ T := by
    have hp := ENNReal.toReal_mono (torusNorm_lt_top q).ne
      (le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val q‖) (orbitPoint i.1 i.2))
    simpa [q,x,h,T] using hp
  have hd := orbit_variation_lower x h (show 0 ≤ T from ENNReal.toReal_nonneg)
    (fun i => orbitPoint_equilateral_norm i.1 i.2) hUpper hfirst
  simpa [h,T,q,orbitEnergy,Fintype.card_prod] using hd

private theorem orbit_error_lower (k e : Fin 17 → ℝ) :
    orbitEnergy (chartQuadratic k)-12*chartDistance k*chartDistance e ≤
      orbitEnergy (chartQuadratic (k+e)) := by
  have h (i : Fin 3 × Bool) := local_orbit_variation_error k e (orbitPoint i.1 i.2)
  have hs := sum_le_sum (s := (univ : Finset (Fin 3 × Bool))) (fun i _ => h i)
  unfold orbitEnergy
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hs
  norm_num at hs
  linarith only [hs]

private theorem kernel_deficit_bounds {a k e : Fin 17 → ℝ} (heq : a = k+e)
    (hE : chartDistance e ≤ 30000000*(chartDistance a)^2)
    (ha : 0 < chartDistance a) (hs : chartDistance a ≤ 1/10^15) :
    chartDistance a/2 < chartDistance k ∧ chartDistance k ≤ 2*chartDistance a := by
  have h₀ := chartDistance_reverse k e
  have h₁ := chartDistance_triangle k e
  rw [← heq] at h₀ h₁
  have hh := mul_le_mul_of_nonneg_right hs ha.le
  constructor <;> nlinarith only [h₀,h₁,hE,hh,ha]

/-- Explicit 10⁻¹⁵ local comparison, in ordinary coefficients and in the
gauge of zero real first variation against the homogeneous supporting
functional. -/
theorem pinned_chart_local_rigidity (a : Fin 17 → ℝ)
    (hg : (modelChartValue a).re = 0)
    (ha : 0 < chartDistance a) (hs : chartDistance a ≤ 1/10^15) :
    (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal <
      gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  by_contra! hbad
  let ε := chartDistance a
  let U := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal
  let T := (torusNorm (equilateralPolynomial+chartQuadratic a)).toReal
  obtain ⟨k,e,hke,hK,hE,hU,hB⟩ := local_upper_reduction a hg hbad
  obtain ⟨hk₁,hk₂⟩ := kernel_deficit_bounds hke hE ha hs
  let x := fun i => k (squareColumn i)
  have hk : k = chartVector (Real.sqrt 13) x := (full_contact_kernel k).1 hK
  have hsmall : chartDistance k ≤ (1/1000 : ℝ) := by linarith only [hk₂,hs]
  have hxsmall : chartDistance (chartVector (Real.sqrt 13) x) ≤ (1/1000 : ℝ) := hk ▸ hsmall
  let V := centerEnergy x
  let P := (pinnedNorm 2 (equilateralPolynomial+contactPolynomial k)).toReal
  let M := 3*(alpha+1)
  have hc : gamma*equilateralSize = M := by
    dsimp [M,equilateralSize]
    field_simp [gamma_pos.ne']
  have hP : P^2 ≤ M^2+33*V := by
    simpa [P,hk,M,V] using kernel_operator_square x hxsmall
  have hχ : (contactChi (Real.sqrt 13))^2+4 ≤ 533 := by
    have h := abs_le.mpr ⟨contactChi_bounds.1,contactChi_bounds.2.trans (by norm_num)⟩
    have h' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 23)).2 h
    rw [sq_abs] at h'
    nlinarith only [h']
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hdist : chartDistance k ^2 ≤ 15*(squareMean x)^2+533*V := by
    rw [hk,kernel_distance_sq]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hχ hV) _
  have hgap := corrected_variation_gap ha hs hk₁ hV (sq_nonneg (squareMean x))
    (show 3 ≤ (3 : ℝ) by norm_num) (show 100 ≤ (100 : ℝ) by norm_num) hdist
  have hScalar : equilateralSize^2+orbitEnergy (chartQuadratic a) ≤ T^2 := scalar_orbit_lower a hg
  have hDiff := orbit_error_lower k e
  have hkQ : chartQuadratic k = contactPolynomial k := by rw [hk,chartKernel_quadratic]
  rw [← hke,hkQ] at hDiff
  have hVar := kernel_orbit_energy_lower x
  rw [← hk] at hVar
  have hdiff' : orbitEnergy (contactPolynomial k)-12*chartDistance k*chartDistance e ≤
      T^2-equilateralSize^2 := hDiff.trans (by linarith only [hScalar])
  have hgen := mul_le_mul_of_nonneg_left hdiff' (sq_nonneg gamma)
  have hγ : gamma^2 ≤ 2 := by nlinarith [gamma_bounds.2,gamma_pos]
  have hShift : gamma^2*(12*chartDistance k*chartDistance e) ≤ 1440000000*ε^3 := by
    have hK0 := chartDistance_nonneg k
    have hE0 := chartDistance_nonneg e
    have h₁ := mul_le_mul hk₂ hE hE0 (mul_nonneg (by norm_num) ha.le)
    have h₂ : 12*chartDistance k*chartDistance e ≤ 720000000*ε^3 := by
      have hh := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 12)
      nlinarith only [hh]
    have h₀ : 0 ≤ 12*chartDistance k*chartDistance e :=
      mul_nonneg (mul_nonneg (by norm_num) hK0) hE0
    have h₃ := mul_le_mul hγ h₂ h₀ (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h₃]
  have hGapSq : (3/125 : ℝ)*ε^2 < (gamma*T)^2-P^2 := by
    change (3/125 : ℝ)*ε^2 <
      3*(squareMean x)^2 + (100-33)*V - 1440000000*ε^3 at hgap
    have heq : gamma^2*equilateralSize^2 = M^2 := by rw [← mul_pow,hc]
    simp only [mul_sub,heq] at hgen
    have hT' : gamma^2*orbitEnergy (contactPolynomial k) ≤
        (gamma*T)^2-M^2+1440000000*ε^3 := by
      rw [mul_pow]
      linarith only [hgen,hShift]
    linarith only [hgap,hVar,hT',hP]
  have hEven := local_chart_even a
  change ‖chartCoefficient a 0‖ + T ≤ U at hEven
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hM : 0 ≤ M ∧ M ≤ 27/5 := by constructor <;> dsimp [M] <;> linarith [alpha_bounds.1,alpha_bounds.2]
  have hPnon : 0 ≤ P := ENNReal.toReal_nonneg
  have hP6 : P ≤ 6 := by
    obtain ⟨_,_,hv'⟩ := kernel_small_mixed x hxsmall
    apply (sq_le_sq₀ hPnon (by norm_num : (0 : ℝ) ≤ 6)).1
    have hh := (sq_le_sq₀ hM.1 (by norm_num : (0 : ℝ) ≤ 27/5)).2 hM.2
    nlinarith only [hP,hv',hh]
  have hT6 : gamma*T < 6 := by
    have ht : T ≤ equilateralSize+12000*ε^2 := by linarith only [hEven,hU,norm_nonneg (chartCoefficient a 0)]
    have hp := mul_le_mul_of_nonneg_left ht gamma_pos.le
    have hg' := mul_le_mul_of_nonneg_right (show gamma ≤ 2 by linarith [gamma_bounds.2])
      (by positivity : 0 ≤ 12000*ε^2)
    have hεsq := (sq_le_sq₀ ha.le (by norm_num : (0 : ℝ) ≤ 1/10^15)).2 hs
    nlinarith only [hp,hg',hc,hM.2,hεsq]
  have hStrict := local_strict_from_squared_gap ha hs (by linarith only [hT6,hP6])
    (mul_nonneg gamma_pos.le hT) hPnon hGapSq hB
  have hbad' := mul_le_mul_of_nonneg_left hEven gamma_pos.le
  have hg := mul_le_mul_of_nonneg_right (show 1 ≤ gamma by linarith [gamma_bounds.1])
    (norm_nonneg (chartCoefficient a 0))
  change gamma*U ≤ _ at hbad
  nlinarith only [hbad,hStrict,hbad',hg]

end Tridisk.ContactGeometry
