import Tridisk.ContactGeometry.ExtremeContactJet
import Tridisk.ContactGeometry.ExponentialContactGap
import Tridisk.ContactGeometry.TorusNullDirection
import Tridisk.ContactGeometry.TorusContactChart
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Tridisk.ContactGeometry

open MvPolynomial Complex Filter Asymptotics
open scoped Topology ComplexConjugate

abbrev ContactAngles := Fin 3 → ℝ

/-- The manuscript's angular Hessian as a bilinear map. -/
noncomputable def secondVariationHessian (p : Polynomial 3) (z : Torus 3) :
    ContactAngles →ₗ[ℝ] ContactAngles →ₗ[ℝ] ℝ where
  toFun := torusContactHessianLinear p z.val
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change torusContactHessianLinear p z.val (u+v) w =
        torusContactHessianLinear p z.val u w + torusContactHessianLinear p z.val v w
    simp only [torusContactHessianLinear_apply]
    rw [torusContactHessian_symm p z.val (u+v) w]
    rw [← torusContactHessianLinear_apply, map_add]
    simp only [torusContactHessianLinear_apply]
    rw [torusContactHessian_symm p z.val w u,torusContactHessian_symm p z.val w v]
  map_smul' t v := by
    apply LinearMap.ext
    intro w
    change torusContactHessianLinear p z.val (t•v) w =
        t * torusContactHessianLinear p z.val v w
    simp only [torusContactHessianLinear_apply]
    rw [torusContactHessian_symm p z.val (t•v) w]
    rw [← torusContactHessianLinear_apply, map_smul, smul_eq_mul]
    simp only [torusContactHessianLinear_apply]
    rw [torusContactHessian_symm p z.val w v]

@[simp] theorem secondVariationHessian_apply (p : Polynomial 3) (z : Torus 3)
    (u v : ContactAngles) : secondVariationHessian p z u v = torusContactHessian p z.val u v :=
  rfl

theorem secondVariationHessian_uniform (p : Polynomial 3) (z : Torus 3)
    (hNeg : ∀ v ≠ 0, torusContactHessian p z.val v v < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, secondVariationHessian p z v v / 2 ≤ -c * ‖v‖^2 := by
  let H := secondVariationHessian p z
  let Q (v : ContactAngles) : ℝ := -H v v / 2
  have hC : Continuous Q := by
    have hL : Continuous (fun v : ContactAngles => H v v) := by
      let H' : ContactAngles →L[ℝ] ContactAngles →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp H)
      exact H'.continuous.clm_apply continuous_id
    exact hL.neg.div_const _
  have hScale (t : ℝ) (v : ContactAngles) : Q (t • v) = t^2 * Q v := by
    dsimp [Q]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hPos (v : ContactAngles) (hv : v ≠ 0) : 0 < Q v := by
    dsimp [Q,H]
    linarith only [hNeg v hv]
  obtain ⟨c,hc,hv⟩ := homogeneousQuadratic_uniform_positive Q hC hScale hPos
    ⟨fun _ => 1, by simp [Metric.mem_sphere,dist_zero_right,pi_norm_const]⟩
  refine ⟨c,hc,fun v => ?_⟩
  have ht := hv v
  dsimp [Q,H] at ht
  rw [secondVariationHessian_apply]
  linarith only [ht]

/-- A negative-definite Hessian represents every angular linear covector
uniquely; this is the equation w = H⁻¹g from the manuscript. -/
theorem secondVariationHessian_bijective (p : Polynomial 3) (z : Torus 3)
    (hNeg : ∀ v ≠ 0, torusContactHessian p z.val v v < 0) :
    Function.Bijective (secondVariationHessian p z) := by
  have hInj : Function.Injective (secondVariationHessian p z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hd := DFunLike.congr_fun hv v
    simp only [secondVariationHessian_apply,LinearMap.zero_apply] at hd
    exact (ne_of_lt (hNeg v hn)) hd
  have hDim : Module.finrank ℝ ContactAngles =
      Module.finrank ℝ (Module.Dual ℝ ContactAngles) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := ContactAngles)).symm
  exact ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj⟩

private theorem re_exp_quadratic_model {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (ω : ι → ContactAngles →ₗ[ℝ] ℂ) (v : ContactAngles) :
    (∑ i, c i*(1+ω i v+(ω i v)^2/2)).re =
      exponentialContactValue c ω 0 + exponentialContactGradient c ω v +
        exponentialContactHessian c ω v v / 2 := by
  have ht (a b : ℂ) : (a*(1+b+b^2/2)).re = a.re+(a*b).re+(a*b*b).re/2 := by
    rw [mul_add,mul_add,mul_one,add_re,add_re,← mul_div_assoc,pow_two,← mul_assoc,
      div_eq_mul_inv, mul_comm _ ((2:ℂ)⁻¹)]
    have h : (2:ℂ)⁻¹=Complex.ofReal ((2:ℝ)⁻¹) := by norm_num
    rw [h,Complex.re_ofReal_mul,inv_mul_eq_div]
  simp only [exponentialContactValue,exponentialContactGradient,exponentialContactHessian,
    Complex.re_sum,ht,map_zero,exp_zero,mul_one,Finset.sum_add_distrib,Finset.sum_div]

theorem secondVariation_hessian_remainder {p : Polynomial 3} (hp : polydiskNorm p ≤ 1)
    (z : TorusContact p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:ContactAngles),
      ‖eval (torusAngularChart z.val v).val p‖^2 ≤
        1 + secondVariationHessian p z.val v v / 2 + C*‖v‖^3 := by
  let c := torusPhasePairCoefficient p z.val.val
  let ω := torusPhasePairFrequency p
  have hVal (v : ContactAngles) :
      exponentialContactValue c ω v = ‖eval (torusAngularChart z.val v).val p‖^2 :=
    torusAngularProfile_eq_exponential p z.val.val v
  have hVal₀ : exponentialContactValue c ω 0 = 1 := by
    rw [hVal,torusAngularChart_zero,z.property,one_pow]
  have hMax (v : ContactAngles) : exponentialContactValue c ω v ≤ exponentialContactValue c ω 0 := by
    rw [hVal,hVal₀]
    simpa only [one_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (torus_eval_le_one_of_polydisk hp (torusAngularChart z.val v)) 2
  obtain ⟨C,hC,hRem⟩ := finite_exponential_quadratic_remainder c ω
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ContactAngles) zero_lt_one] with v hv
  have hv1 : ‖v‖≤1 := (show ‖v‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hv).le
  have hr := (Complex.re_le_norm _).trans (hRem v hv1)
  rw [Complex.sub_re,Complex.re_sum,re_exp_quadratic_model,
    exponentialContactGradient_at_max c ω hMax v,hVal₀,add_zero] at hr
  change exponentialContactValue c ω v -
    (1 + exponentialContactHessian c ω v v / 2) ≤ _ at hr
  rw [hVal] at hr
  have hEq : exponentialContactHessian c ω v v = secondVariationHessian p z.val v v := rfl
  rw [hEq] at hr
  linarith only [hr]

private noncomputable def crossCoefficient (p h : Polynomial 3) (z : Torus 3)
    (i : PhaseIndex h × PhaseIndex p) : ℂ :=
  torusPhaseCoefficient h z.val i.1 * conj (torusPhaseCoefficient p z.val i.2)

private noncomputable def crossFrequency (p h : Polynomial 3)
    (i : PhaseIndex h × PhaseIndex p) : ContactAngles →ₗ[ℝ] ℂ :=
  phaseLinearMap i.1.val - phaseLinearMap i.2.val

private theorem torusContactCross_exp (p h : Polynomial 3) (z : Torus 3) (v : ContactAngles) :
    (∑ i, crossCoefficient p h z i * exp (crossFrequency p h i v)) =
      eval (torusAngularChart z v).val h * conj (eval (torusAngularChart z v).val p) := by
  change _ = eval (fun i => z.val i * exp ((v i:ℂ)*I)) h *
      conj (eval (fun i => z.val i * exp ((v i:ℂ)*I)) p)
  rw [← torusPolynomial_eval_exponential h, ← torusPolynomial_eval_exponential p]
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hc : conj (phaseLinearMap j.val v) = -(phaseLinearMap j.val v) := by
    simp [phaseLinearMap, map_mul]
  rw [← exp_conj, hc]
  simp only [crossCoefficient,crossFrequency,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,sub_eq_add_neg,exp_add]
  ring

/-- The real angular gradient of Re(conj(p) h), as a linear functional. -/
noncomputable def secondVariationCrossGradient (p h : Polynomial 3) (z : Torus 3) :
    ContactAngles →ₗ[ℝ] ℝ :=
  ∑ i, reLm.comp ((LinearMap.mulLeft ℝ (crossCoefficient p h z i)).comp (crossFrequency p h i))

theorem secondVariation_cross_remainder (p h : Polynomial 3) (z : Torus 3) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in 𝓝 (0:ContactAngles),
      |(eval (torusAngularChart z v).val h *
          conj (eval (torusAngularChart z v).val p)).re -
        ((eval z.val h * conj (eval z.val p)).re + secondVariationCrossGradient p h z v)|
        ≤ D*‖v‖^2 := by
  obtain ⟨D,hD,hRem⟩ := finite_exponential_linear_remainder (crossCoefficient p h z)
    (crossFrequency p h)
  refine ⟨D,hD,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ContactAngles) zero_lt_one] with v hv
  have hv1 : ‖v‖≤1 := (show ‖v‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hv).le
  have hr := (Complex.abs_re_le_norm _).trans (hRem v hv1)
  have h0 := torusContactCross_exp p h z 0
  simp only [map_zero,exp_zero,mul_one,torusAngularChart_zero] at h0
  rw [Complex.sub_re,torusContactCross_exp p h z] at hr
  have hlin :
      (∑ i, crossCoefficient p h z i*(1+crossFrequency p h i v)).re =
        (eval z.val h * conj (eval z.val p)).re + secondVariationCrossGradient p h z v := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,Complex.add_re,h0,secondVariationCrossGradient,
      Complex.re_sum,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,reLm_coe]
  rw [hlin] at hr
  exact hr


/-- The linear functional in the second-variation formula is the actual
Fréchet derivative of the real cross term in angular coordinates. -/
theorem secondVariation_hasFDerivAt_cross (p h : Polynomial 3) (z : Torus 3) :
    HasFDerivAt (fun v : ContactAngles => (eval (torusAngularChart z v).val h *
      conj (eval (torusAngularChart z v).val p)).re)
      (LinearMap.toContinuousLinearMap (secondVariationCrossGradient p h z)) 0 := by
  let F (v : ContactAngles) : ℝ :=
    (eval (torusAngularChart z v).val h * conj (eval (torusAngularChart z v).val p)).re
  let L := secondVariationCrossGradient p h z
  obtain ⟨D,_,hD⟩ := secondVariation_cross_remainder p h z
  have hBig : (fun v : ContactAngles => F v - F 0 - L v) =O[𝓝 0]
      (fun v : ContactAngles => ‖v‖^2) := by
    apply Asymptotics.IsBigO.of_bound D
    filter_upwards [hD] with v hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖v‖)]
    simpa only [F,L,torusAngularChart_zero,sub_add_eq_sub_sub] using hv
  have hSmall := hBig.trans_isLittleO
    (isLittleO_norm_pow_id (E' := ContactAngles) (n := 2) (by decide : 1 < 2))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [F,L,zero_add,LinearMap.coe_toContinuousLinearMap'] using hSmall

end Tridisk.ContactGeometry
