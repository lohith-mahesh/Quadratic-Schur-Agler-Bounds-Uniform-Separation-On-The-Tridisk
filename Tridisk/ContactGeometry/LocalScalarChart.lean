import Tridisk.ContactGeometry.LocalChartCoefficients
import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.ContactGeometry.EvenFaceNorm
import Tridisk.Homogeneous.SupportingFunctional
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! The scalar comparison in ordinary local coefficient coordinates.
The normalization is vanishing real change in the equilateral functional. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset
open scoped ENNReal

noncomputable def chartLinear (a : Fin 17 → ℝ) : Polynomial 3 :=
  linearComponent ![chartCoefficient a 1, chartCoefficient a 2, chartCoefficient a 3]

noncomputable def chartQuadratic (a : Fin 17 → ℝ) : Polynomial 3 :=
  let c := chartCoefficient a
  C (c 4)*(X 0*X 0)+C (c 5)*(X 1*X 1)+C (c 6)*(X 2*X 2)+
    C (c 7)*(X 0*X 1)+C (c 8)*(X 0*X 2)+C (c 9)*(X 1*X 2)

theorem chart_parts (a : Fin 17 → ℝ) :
    contactPolynomial a = C (chartCoefficient a 0) + chartLinear a + chartQuadratic a := by
  rw [contactPolynomial_eq_coeff_sum]
  simp [chartLinear, chartQuadratic, linearComponent, Fin.sum_univ_succ, Fin.sum_univ_three,
    contactMonomial, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

theorem chartQuadratic_homogeneous (a : Fin 17 → ℝ) : (chartQuadratic a).IsHomogeneous 2 := by
  have h (i j : Fin 3) (u : ℂ) : (C u*(X i*X j)).IsHomogeneous 2 :=
    (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  unfold chartQuadratic
  exact (((((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)

theorem chart_quadratic_functional (a : Fin 17 → ℝ) :
    (gamma : ℂ)*supportingFunctional (chartQuadratic a) = modelChartValue a := by
  rw [modelChartValue_six]
  simp only [chartQuadratic, supportingFunctional_add, supportingFunctional_C_mul, mul_add]
  have h (u : ℂ) (i j : Fin 3) :
      (gamma : ℂ)*(u*supportingFunctional (X i*X j)) = u*(equilateralGram i j : ℂ) := by
    rw [← supportingFunctional_moment_scaled]
    ring
  simp [h, equilateralGram_entry]
  ring

theorem gauge_orbit_sum_zero (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0) :
    ∑ t : Fin 3 × Bool,
      (star (eval (orbitPoint t.1 t.2).val equilateralPolynomial) *
        eval (orbitPoint t.1 t.2).val (chartQuadratic a)).re = 0 := by
  have hm := congrArg Complex.re (chart_quadratic_functional a)
  simp only [ha,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left gamma_pos.ne'
  have hS : (6*(equilateralSize : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr equilateralSize_pos.ne')
  have hh := congrArg Complex.re ((eq_div_iff hS).mp (supportingFunctional_eq_orbit_pairs (chartQuadratic a)))
  rw [show (6 : ℂ)*(equilateralSize : ℂ) = ((6*equilateralSize : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hz,zero_mul] at hh
  simpa only [Fintype.sum_prod_type, Complex.re_sum, Complex.star_def] using hh.symm

theorem equilateral_homogeneous : equilateralPolynomial.IsHomogeneous 2 := by
  unfold equilateralPolynomial quadraticPolynomial
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

theorem local_chart_even (a : Fin 17 → ℝ) :
    ‖chartCoefficient a 0‖ +
      (torusNorm (equilateralPolynomial+chartQuadratic a)).toReal ≤
      (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  let q := equilateralPolynomial+chartQuadratic a
  let c := chartCoefficient a 0
  let T := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal
  have hq : q.IsHomogeneous 2 := equilateral_homogeneous.add (chartQuadratic_homogeneous a)
  obtain ⟨z,hz⟩ := exists_torus_norming_point q
  have hz' : (torusNorm q).toReal = ‖eval z.val q‖ := by
    rw [hz, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hbound : ‖c‖+‖eval z.val q‖ ≤ T := by
    apply evenPart_bound (l := eval z.val (chartLinear a))
    intro u hu
    let w : Torus 3 := ⟨fun i => u*z.val i, fun i => by rw [norm_mul, hu, z.property i, one_mul]⟩
    let p := equilateralPolynomial+contactPolynomial a
    have h : ‖eval w.val p‖ ≤ T := by
      have h' := ENNReal.toReal_mono (torusNorm_lt_top p).ne
        (le_iSup (fun v : Torus 3 => ENNReal.ofReal ‖eval v.val p‖) w)
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ← polydiskNorm_eq_torusNorm] at h'
      exact h'
    have he : p = C c + chartLinear a + q := by simp [p,c,q,chart_parts]; ring
    have hl : eval w.val (chartLinear a) = u*eval z.val (chartLinear a) := by
      simp only [chartLinear, eval_linearComponent, w, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hq' : eval w.val q = u^2*eval z.val q := eval_homogeneous_quadratic_scale hq u z.val
    rw [he,map_add,map_add,eval_C,hl,hq'] at h
    simpa only [mul_zero,add_zero] using h
  change ‖c‖ + (torusNorm q).toReal ≤ T
  rwa [hz']

theorem local_chart_lower {a : Fin 17 → ℝ} (ha : (modelChartValue a).re = 0) :
    equilateralSize+‖chartCoefficient a 0‖ ≤
      (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  let q := equilateralPolynomial+chartQuadratic a
  let c := chartCoefficient a 0
  let T := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal
  have hq : q.IsHomogeneous 2 := equilateral_homogeneous.add (chartQuadratic_homogeneous a)
  have hF : (supportingFunctional q).re = equilateralSize := by
    have hm := congrArg Complex.re (chart_quadratic_functional a)
    rw [ha, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hm
    have hz := (mul_eq_zero.mp hm).resolve_left gamma_pos.ne'
    simp [q, supportingFunctional_add, supportingFunctional_norming, hz]
  have hqtop : torusNorm q ≠ ⊤ := (torusNorm_lt_top q).ne
  have hS : equilateralSize ≤ (torusNorm q).toReal := by
    have h := ENNReal.toReal_mono hqtop (supportingFunctional_le_torusNorm q)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
    rw [← hF]
    exact (Complex.re_le_norm _).trans h
  have he := local_chart_even a
  change ‖chartCoefficient a 0‖ + (torusNorm q).toReal ≤ T at he
  linarith only [he,hS]

end Tridisk.ContactGeometry
