import Tridisk.FreeCoordinate.PeakAngularDerivative
import Tridisk.FreeCoordinate.PeakCenterGradient
import Tridisk.FreeCoordinate.CayleyAngularSegment
import Tridisk.FreeCoordinate.StationarityEnclosure
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Quantitative localization of a stationary maximum within the
canonical rectangle from the rational center residual. -/

namespace Tridisk.FreeCoordinate

open Complex Finset Set Certificates.PinnedDual
open scoped ComplexConjugate

private theorem angularCurve_grad_at_zero (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    deriv (fun t => Complex.normSq (angularCurve z x 0 t)) 0 =
      ∑ i, x i * peakAngularGradient z i := by
  rw [(derivative_normSq (angularCurve_hasDerivAt z x 0 0)).deriv,
    angularCurve_at_zero_zero,angularCurve_at_zero_one,← mul_assoc]
  have he (v : ℂ) : (v*I).re = -v.im := by simp [Complex.mul_re]
  rw [he,mul_neg,Finset.mul_sum,Complex.im_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,zero_add,sub_zero,peakAngularGradient]
  ring

noncomputable def centerDisplacement (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  twoAngleDisplacement (peakRationalCenter i) (u i)

noncomputable def centerProfile (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  Complex.normSq (angularCurve peakCenterPoint (centerDisplacement u) 0 t)

/-- On the canonical angular segment, a stationary maximum lies within
the 10⁻⁵⁵ coordinate box around the rational center. -/
theorem canonicalPeak_enclosed (u : Fin 3 → ℝ)
    (hc : ∀ i, (peakEndpoints 2 i).Encloses peakScale (peakRationalCenter i))
    (hu : ∀ i, (peakEndpoints 2 i).Encloses peakScale (u i))
    (hc₁ : ∀ i, peakRationalCenter i ∈ Icc (-1 : ℝ) 1)
    (hu₁ : ∀ i, u i ∈ Icc (-1 : ℝ) 1)
    (hmax : IsLocalMax (centerProfile u) 1) :
    ∀ i, |u i-peakRationalCenter i| < 1/(10^55 : ℝ) := by
  let x := centerDisplacement u
  let d := Real.sqrt (∑ i, (x i)^2)
  let g := deriv (centerProfile u)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = ∑ i, (x i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hcoord (i : Fin 3) : |x i| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg _) hd0).1
    rw [sq_abs,hd2]
    exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have hSlope (t : ℝ) : HasDerivAt g (qform (angularMatrix
      (angularRotate peakCenterPoint x t)) x) t :=
    angularCurve_hasDerivAt_deriv_normSq peakCenterPoint x t
  have hGap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      qform (angularMatrix (angularRotate peakCenterPoint x t)) x ≤ -(1/1000 : ℝ)*d^2 := by
    let v := fun i => chartAngularSegment (peakRationalCenter i) (u i) t
    have hv (i : Fin 3) : (peakEndpoints 2 i).Encloses peakScale (v i) :=
      (peakEndpoints_contains_iff 2 i _).2
        (chartAngularSegment_mem ((peakEndpoints_contains_iff 2 i _).1 (hc i))
          ((peakEndpoints_contains_iff 2 i _).1 (hu i)) ht)
    have hrot : (fun i => chart (peakRotation 2 i) (v i)) =
        angularRotate peakCenterPoint x t := funext fun i => chartAngularSegment_eval (peakRotation 2 i) ht
    have hh := angularMatrix_peak_strict 2 v x hv
    rw [hrot,← hd2] at hh
    exact hh
  have hinit : g 0 ≤ (3/(10^60 : ℝ))*d := by
    change deriv (fun t => Complex.normSq (angularCurve peakCenterPoint x 0 t)) 0 ≤ _
    rw [angularCurve_grad_at_zero]
    have h (i : Fin 3) : x i*peakAngularGradient peakCenterPoint i ≤ d*(1/(10^60 : ℝ)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hcoord i) (peakAngularGradient_center_small i).le (abs_nonneg _) hd0
    have hSum := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => h i
    simp only [Fin.sum_univ_three] at hSum ⊢
    nlinarith only [hSum]
  have hr := stationary_distance_of_segment_gap g (δ := (1/1000 : ℝ))
    (ε := (3/(10^60 : ℝ))) (by norm_num) (by norm_num) hd0
    (fun t _ => (hSlope t).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_,hSlope t,hGap t ⟨ht.1.le,ht.2.le⟩⟩) hinit hmax.deriv_eq_zero
  intro i
  apply lt_of_le_of_lt ((chart_parameter_distance_le (hu₁ i) (hc₁ i)).trans ?_)
    (hr.trans_lt (by norm_num))
  have he : 2*Real.arctan (u i)-2*Real.arctan (peakRationalCenter i) = x i := by
    dsimp [x,centerDisplacement,twoAngleDisplacement]
    ring
  rw [he]
  exact hcoord i

end Tridisk.FreeCoordinate
