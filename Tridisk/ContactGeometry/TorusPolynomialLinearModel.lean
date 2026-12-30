import Tridisk.ContactGeometry.ExtremeContactJet
import Tridisk.ContactGeometry.FiniteExponentialRemainder
import Tridisk.ContactGeometry.TorusAngularExponential
import Tridisk.ContactGeometry.TorusContactChart

/-! The ordinary polynomial angular derivative is the linear part of the
finite torus exponential expansion. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Complex Filter
open scoped Topology

private theorem eval_angularDerivative_monomial (z : Fin 3 → ℂ) (j : Fin 3)
    (m : Fin 3 →₀ ℕ) (a : ℂ) :
    eval z (angularDerivative j (monomial m a)) = (m j:ℂ)*I*(a*∏ i,z i^m i) := by
  change eval z ((C I * X j) * pderiv j (monomial m a)) = _
  rw [mul_assoc,X_mul_pderiv_monomial,map_mul,map_nsmul,eval_C,eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul]
  ring

theorem eval_angularDerivative_supported_sum (p : Polynomial 3) (z : Fin 3 → ℂ) (j : Fin 3) :
    eval z (angularDerivative j p) =
      ∑ m : PhaseIndex p, (m.val j:ℂ)*I*torusPhaseCoefficient p z m := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,eval_angularDerivative_monomial,torusPhaseCoefficient]
  rw [Finset.univ_eq_attach]
  exact (Finset.sum_attach _ _).symm

/-- Linear part of the complex scalar evaluation in relative torus angles. -/
noncomputable def torusPolynomialAngularLinear (p : Polynomial 3) (z : Fin 3 → ℂ) :
    (Fin 3 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (∑ m : PhaseIndex p, (LinearMap.mulLeft ℝ (torusPhaseCoefficient p z m)).comp
      (phaseLinearMap m.val))

theorem torusPolynomialAngularLinear_apply (p : Polynomial 3) (z : Fin 3 → ℂ)
    (v : Fin 3 → ℝ) :
    torusPolynomialAngularLinear p z v =
      ∑ j, (v j:ℂ)*eval z (angularDerivative j p) := by
  simp only [torusPolynomialAngularLinear,LinearMap.coe_toContinuousLinearMap',
    LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    eval_angularDerivative_supported_sum]
  simp only [phaseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,angularWeight]
  push_cast
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem torusPolynomialAngularLinear_remainder (p : Polynomial 3) (z : Torus 3) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ v in 𝓝 (0:Fin 3 → ℝ),
      ‖eval (torusAngularChart z v).val p -
        (eval z.val p+torusPolynomialAngularLinear p z.val v)‖≤B*‖v‖^2 := by
  obtain ⟨B,hB,hRem⟩ :=
    finite_exponential_linear_remainder (torusPhaseCoefficient p z.val)
      (fun m => phaseLinearMap m.val)
  have h0 := torusPolynomial_eval_exponential p z.val 0
  simp only [map_zero,exp_zero,mul_one,Pi.zero_apply,ofReal_zero,zero_mul] at h0
  have hlin (v : Fin 3 → ℝ) :
      (∑ m : PhaseIndex p, torusPhaseCoefficient p z.val m*(1+phaseLinearMap m.val v)) =
        eval z.val p+torusPolynomialAngularLinear p z.val v := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,h0,torusPolynomialAngularLinear,
      LinearMap.coe_toContinuousLinearMap',LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Fin 3 → ℝ) zero_lt_one] with v hv
  have hv1 : ‖v‖≤1 := (show ‖v‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hv).le
  simpa only [torusPolynomial_eval_exponential,hlin,torusAngularChart] using hRem v hv1

theorem torusPolynomialAngularLinear_lipschitz_origin (p : Polynomial 3) (z : Torus 3) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ v in 𝓝 (0:Fin 3 → ℝ),
      ‖eval (torusAngularChart z v).val p-eval z.val p‖≤A*‖v‖ := by
  obtain ⟨B,hB,hRem⟩ := torusPolynomialAngularLinear_remainder p z
  let L := torusPolynomialAngularLinear p z.val
  refine ⟨B+‖L‖,add_nonneg hB (norm_nonneg _),?_⟩
  filter_upwards [hRem,Metric.ball_mem_nhds (0:Fin 3 → ℝ) zero_lt_one] with v hv hv1
  let q := eval (torusAngularChart z v).val p
  let p₀ := eval z.val p
  have h1 : ‖v‖≤1 := (show ‖v‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hv1).le
  have hsq : ‖v‖^2≤‖v‖ := by
    rw [pow_two]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  calc
    ‖q-p₀‖ ≤ ‖q-(p₀+L v)‖+‖L v‖ := by
      simpa only [sub_add_eq_sub_sub,sub_add_cancel] using norm_add_le (q-(p₀+L v)) (L v)
    _ ≤ B*‖v‖^2+‖L‖*‖v‖ := add_le_add hv (L.le_opNorm v)
    _ ≤ B*‖v‖+‖L‖*‖v‖ := add_le_add_right (mul_le_mul_of_nonneg_left hsq hB) _
    _ = _ := by rw [add_mul]

end Tridisk.ContactGeometry
