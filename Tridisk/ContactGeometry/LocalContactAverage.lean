import Tridisk.ContactGeometry.ContactOrbits
import Tridisk.ContactGeometry.LocalScalarChart
import Tridisk.ContactGeometry.ContactAverage
import Tridisk.ContactGeometry.ContactKernel

/-! The norming orbit cancels the first variation in the real-square
gauge. A scalar excess of order ε² then bounds every contact residual. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Tridisk.Certificates.ContactMinor Finset
open scoped Matrix ENNReal

private theorem star_mul_unit {u : ℂ} (hu : ‖u‖ = 1) : star u*u = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu, one_pow]
  exact Complex.ofReal_one

private theorem rotated_contact_pair {u c l q s : ℂ} (hu : ‖u‖ = 1) :
    star (u^2*s)*(c+u*l+u^2*q) =
      (star s*c)*(star u)^2 + (star s*l)*star u + star s*q := by
  have h := star_mul_unit hu
  have h₁ : (star u)^2*u^2 = 1 := by rw [←mul_pow,h,one_pow]
  have h₂ : (star u)^2*u = star u := by rw [pow_two,mul_assoc,h,mul_one]
  calc
    _ = (star s*c)*(star u)^2 + (star s*l)*((star u)^2*u) +
        (star s*q)*((star u)^2*u^2) := by simp only [star_mul,star_pow]; ring
    _ = _ := by rw [h₁,h₂,mul_one]

private theorem rotated_chart_evaluation (a : Fin 17 → ℝ) (u : ℂ) (z : Fin 3 → ℂ) :
    eval (fun i => u*z i) (contactPolynomial a) =
      chartCoefficient a 0+u*eval z (chartLinear a)+u^2*eval z (chartQuadratic a) := by
  rw [chart_parts, map_add, map_add, eval_C,
    eval_homogeneous_quadratic_scale (chartQuadratic_homogeneous a)]
  congr 1
  simp only [chartLinear, eval_linearComponent, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem local_tests_zero (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0) :
    ∑ j : Fin 48, (contactMatrix *ᵥ a) j = 0 := by
  let F := fun i e =>
    star (eval (orbitPoint i e).val equilateralPolynomial) * eval (orbitPoint i e).val (chartQuadratic a)
  have hsum : ∑ i : Fin 3, ∑ e : Bool, (F i e).re = 0 := by
    simpa only [Fintype.sum_prod_type,F] using gauge_orbit_sum_zero a ha
  calc
    ∑ j : Fin 48, (contactMatrix *ᵥ a) j =
        ∑ t : Fin 3 × Bool × Fin 8, (contactMatrix *ᵥ a) (contactIndexEquiv t) :=
      (Equiv.sum_comp contactIndexEquiv _).symm
    _ = ∑ i : Fin 3, ∑ e : Bool, 8*(F i e).re := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
      simp_rw [polynomial_contact_map, equilateral_contact_value, contactLocation_orbit,
        eval_homogeneous_quadratic_scale equilateral_homogeneous, rotated_chart_evaluation,
        rotated_contact_pair (eightPhase_norm _)]
      exact common_phase_average _ _ _
    _ = 0 := by simp only [← mul_sum, hsum, mul_zero]

theorem local_tests_upper (a : Fin 17 → ℝ) (r : Fin 48) :
    let T := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal
    (contactMatrix *ᵥ a) r ≤ equilateralSize*(T-equilateralSize) := by
  let p := equilateralPolynomial+contactPolynomial a
  let T := (polydiskNorm p).toReal
  let z : Torus 3 := ⟨contactLocation r, contactLocation_norm r⟩
  obtain ⟨⟨i,e,k⟩, rfl⟩ := contactIndexEquiv.surjective r
  have hz : ‖eval z.val equilateralPolynomial‖ = equilateralSize := by
    change ‖eval (contactLocation (contactIndexEquiv (i,e,k))) equilateralPolynomial‖ = _
    rw [contactLocation_orbit, eval_homogeneous_quadratic_scale equilateral_homogeneous,
      norm_mul, norm_pow, eightPhase_norm, one_pow, one_mul, orbitPoint_equilateral_norm]
  have hp : ‖eval z.val p‖ ≤ T := by
    unfold T
    rw [polydiskNorm_eq_torusNorm]
    have h := ENNReal.toReal_mono (torusNorm_lt_top p).ne
      (le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val p‖) z)
    simpa using h
  let s := eval z.val equilateralPolynomial
  have h₁ : (star s*eval z.val p).re ≤ equilateralSize*T := by
    calc
      _ ≤ ‖star s*eval z.val p‖ := Complex.re_le_norm _
      _ = equilateralSize*‖eval z.val p‖ := by rw [norm_mul,norm_star, show ‖s‖ = _ from hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp equilateralSize_pos.le
  have hs : (star s*s).re = equilateralSize^2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re,
      show ‖s‖ = _ from hz]
  rw [polynomial_contact_map, equilateral_contact_value]
  change (star s * eval z.val (contactPolynomial a)).re ≤ equilateralSize*(T-equilateralSize)
  have he : eval z.val (contactPolynomial a) = eval z.val p-s := by simp [p,s]
  rw [he, mul_sub, Complex.sub_re, hs]
  nlinarith only [h₁]

theorem local_contact_decomposition (a : Fin 17 → ℝ) {ε : ℝ}
    (ha : (modelChartValue a).re = 0)
    (hscalar : (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal -
      equilateralSize ≤ 12000*ε^2) :
    ∃ k e : Fin 17 → ℝ, a = k+e ∧ contactMatrix *ᵥ k = 0 ∧
      Real.sqrt (∑ j : Fin 17, (e j)^2) ≤ 30000000*ε^2 := by
  have hS : equilateralSize ≤ 5 := by
    unfold equilateralSize
    apply (div_le_iff₀ gamma_pos).2
    linarith [alpha_bounds.2, gamma_bounds.1]
  have hcap := mul_le_mul_of_nonneg_right hS (show (0 : ℝ) ≤ 12000*ε^2 by positivity)
  have htop (i : Fin 48) : (contactMatrix *ᵥ a) i ≤ 60000*ε^2 :=
    (local_tests_upper a i).trans ((mul_le_mul_of_nonneg_left hscalar equilateralSize_pos.le).trans
      (by nlinarith only [hcap]))
  apply certified_contact_decomposition
  intro j
  simpa only [mul_assoc] using contact_average_abs_bound (by positivity) htop (local_tests_zero a ha) j

end Tridisk.ContactGeometry
