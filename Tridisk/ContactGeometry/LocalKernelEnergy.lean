import Tridisk.ContactGeometry.LocalKernelPolynomial
import Tridisk.ContactGeometry.LocalCoefficientError
import Tridisk.ContactGeometry.LocalChartDistance

/-! Positivity slack for the actual contact kernel, with its scalar
variation and operator norm measured in ordinary coefficient distance. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial
open scoped ENNReal

noncomputable def centerEnergy (a : Fin 3 → ℝ) : ℝ := ∑ i, (centerMixed a i)^2

theorem kernel_distance_sq (a : Fin 3 → ℝ) :
    (chartDistance (chartVector (Real.sqrt 13) a))^2 =
      15*(squareMean a)^2+(contactChi (Real.sqrt 13)^2+4)*centerEnergy a := by
  rw [chartDistance,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), chart_coefficient_energy]
  have he (i : Fin 3) : a i-squareMean a = contactChi (Real.sqrt 13)*centerMixed a i :=
    (centerMixed_diag a i).symm
  simp_rw [he, mul_pow, ← mul_sum]
  unfold centerEnergy
  have hc := contactChi_mul_contactSlope
  have hc' := congrArg (fun x : ℝ => x^2) hc
  change (contactChi (Real.sqrt 13)*contactSlope (Real.sqrt 13))^2 = (1 : ℝ)^2 at hc'
  rw [mul_pow,one_pow] at hc'
  nlinarith only [congrArg (fun x : ℝ => x*(∑ i, centerMixed a i^2)) hc']

theorem kernel_small_mixed (a : Fin 3 → ℝ)
    (h : chartDistance (chartVector (Real.sqrt 13) a) ≤ 1/1000) :
    |squareMean a| ≤ 1/1000 ∧ (∀ i, |centerMixed a i| ≤ 1/1000) ∧
      centerEnergy a ≤ 1/1000 := by
  let n := chartDistance (chartVector (Real.sqrt 13) a)
  let v := centerEnergy a
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have he := kernel_distance_sq a
  change n^2 = _+_*v at he
  have hB : (squareMean a)^2 ≤ n^2 := by
    have hh := mul_nonneg (show 0 ≤ contactChi (Real.sqrt 13)^2+4 by positivity) hv
    nlinarith only [he,hh,sq_nonneg (squareMean a)]
  have hV : v ≤ n^2 := by
    have hh := mul_nonneg (sq_nonneg (contactChi (Real.sqrt 13))) hv
    nlinarith only [he,hh,sq_nonneg (squareMean a),hv]
  refine ⟨?_,fun i => ?_,?_⟩
  · exact ((sq_le_sq₀ (abs_nonneg _) hn).1 (by simpa [sq_abs] using hB)).trans h
  · have hi : (centerMixed a i)^2 ≤ v := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
    exact ((sq_le_sq₀ (abs_nonneg _) hn).1 (by simpa [sq_abs] using hi.trans hV)).trans h
  · have hn' := (sq_le_sq₀ hn (by norm_num : (0 : ℝ) ≤ 1/1000)).2 h
    exact hV.trans (hn'.trans (by norm_num))

theorem kernel_operator_square (a : Fin 3 → ℝ)
    (h : chartDistance (chartVector (Real.sqrt 13) a) ≤ 1/1000) :
    ((FiniteMoments.pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) a))).toReal)^2
      ≤ (3*(alpha+1))^2+33*centerEnergy a := by
  obtain ⟨hB,hb,hv⟩ := kernel_small_mixed a h
  let P := equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) a)
  have hs := kernel_polynomial_pinned_upper a hB hb hv
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal (by
    have hd := (abs_le.mp hB).2
    apply add_nonneg (by linarith [alpha_bounds.1])
    apply div_nonneg (by positivity) (by linarith))] at hn
  exact corrected_operator_square_bound (by linarith [alpha_bounds.1])
    (by linarith [alpha_bounds.2]) hB (sum_nonneg fun _ _ => sq_nonneg _) hv
    ENNReal.toReal_nonneg hn

end Tridisk.ContactGeometry
