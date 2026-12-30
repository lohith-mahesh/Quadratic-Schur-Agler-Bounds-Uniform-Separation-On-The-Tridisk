import Tridisk.ContactGeometry.AngularPerturbationCost
import Tridisk.ContactGeometry.ExtremeContactDefinition
import Tridisk.ContactGeometry.ExponentialContactGap
import Tridisk.ContactGeometry.TorusNullDirection
import Tridisk.ContactGeometry.TorusPolynomialLinearModel

/-! Negative-definite contacts of an extreme scalar quadratic satisfy
the exact five-jet dimension obstruction. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial Filter
open scoped ComplexConjugate Topology

private theorem torusContact_exp_value (p : Polynomial 3) (z : TorusContact p)
    (v : Fin 3 → ℝ) :
    exponentialContactValue (torusPhasePairCoefficient p z.val.val) (torusPhasePairFrequency p) v =
      ‖eval (torusAngularChart z.val v).val p‖^2 :=
  torusAngularProfile_eq_exponential p z.val.val v

private theorem torusContact_exp_origin (p : Polynomial 3) (z : TorusContact p) :
    exponentialContactValue (torusPhasePairCoefficient p z.val.val) (torusPhasePairFrequency p) 0=1 := by
  rw [torusContact_exp_value p z,torusAngularChart_zero,z.property,one_pow]

private theorem torusContact_exp_max {p : Polynomial 3} (h : polydiskNorm p≤1)
    (z : TorusContact p) (v : Fin 3 → ℝ) :
    exponentialContactValue (torusPhasePairCoefficient p z.val.val) (torusPhasePairFrequency p) v ≤
      exponentialContactValue (torusPhasePairCoefficient p z.val.val) (torusPhasePairFrequency p) 0 := by
  rw [torusContact_exp_value p z v,torusContact_exp_origin p z]
  simpa only [one_pow] using
    (pow_le_pow_left₀ (norm_nonneg _) (torus_eval_le_one_of_polydisk h (torusAngularChart z.val v)) 2)

theorem torusContact_quadratic_gap {p : Polynomial 3} (h : polydiskNorm p≤1)
    (z : TorusContact p) (hNeg : ∀ v≠0, torusContactHessian p z.val.val v v<0) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ v in 𝓝 (0:Fin 3 → ℝ),
      c*‖v‖^2≤contactSlack (eval (torusAngularChart z.val v).val p) := by
  have hs : (Metric.sphere (0:Fin 3 → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp [Metric.mem_sphere,dist_zero_right,pi_norm_const]⟩
  obtain ⟨b,hb,hGap⟩ := exponentialContact_quadratic_gap _ _
    (torusContact_exp_max h z) hNeg hs
  exact ⟨b,hb,by
    simpa only [torusContact_exp_origin p z,torusContact_exp_value p z,contactSlack] using hGap⟩

theorem torusContact_isolated_of_quadratic_gap {p : Polynomial 3} (z : TorusContact p)
    (hGap : ∃ c : ℝ, 0<c ∧ ∀ᶠ v in 𝓝 (0:Fin 3 → ℝ),
      c*‖v‖^2≤contactSlack (eval (torusAngularChart z.val v).val p)) :
    ∀ᶠ y : Torus 3 in 𝓝 z.val, ‖eval y.val p‖=1 → y=z.val := by
  obtain ⟨c,hc,hGap⟩ := hGap
  have hT : Tendsto (torusAngularDisplacement z.val) (𝓝 z.val) (𝓝 0) := by
    simpa [ContinuousAt] using continuousAt_torusAngularDisplacement z.val
  filter_upwards [hT.eventually hGap] with y hy hY
  simp only [torusAngularChart_displacement,contactSlack,hY,one_pow,sub_self] at hy
  have hw : torusAngularDisplacement z.val y=0 := by
    by_contra hn
    have hh : 0<c*‖torusAngularDisplacement z.val y‖^2 :=
      mul_pos hc (pow_pos (norm_pos_iff.mpr hn) _)
    exact (not_lt_of_ge hy) hh
  simpa only [hw,torusAngularChart_zero] using (torusAngularChart_displacement z.val y).symm

theorem torusContact_quadratic_cost {p : Polynomial 3} {a : TridiskQuadraticCoefficients}
    (ha : contactFiveJet p a=0) (z : TorusContact p) :
    let h := quadraticCoefficientPolynomial a
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ v in 𝓝 (0:Fin 3 → ℝ),
      contactPerturbationCost (eval (torusAngularChart z.val v).val p)
        (eval (torusAngularChart z.val v).val h)≤C*‖v‖^2 := by
  let h := quadraticCoefficientPolynomial a
  let L := torusPolynomialAngularLinear h z.val.val
  obtain ⟨h0,hFirst⟩ := contactFiveJet_zero_constraints ha z
  have hAt : eval z.val.val h=0 := h0
  have hZ (v : Fin 3 → ℝ) : (conj (eval z.val.val p)*L v).re=0 := by
    rw [show L v=∑ j,(v j:ℂ)*eval z.val.val (angularDerivative j h) from torusPolynomialAngularLinear_apply _ _ _,
      Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mul_assoc,mul_comm (conj (eval z.val.val p)),mul_assoc,Complex.re_ofReal_mul,hFirst j,mul_zero]
  exact quadratic_angularPerturbationCost
    (fun v => eval (torusAngularChart z.val v).val p)
    (fun v => eval (torusAngularChart z.val v).val h)
    (eval z.val.val p) L hZ (torusPolynomialAngularLinear_lipschitz_origin p z.val)
    (by simpa only [hAt,zero_add,L] using torusPolynomialAngularLinear_remainder h z.val)

/-- An extreme scalar tridisk quadratic whose contacts all have negative
definite angular Hessian has at least four contacts and an injective
real five-jet map. This is a dimension obstruction, not an exclusion of the
four-contact branch. -/
theorem nondegenerateContacts_count_and_fiveJet {p : Polynomial 3}
    (hExtreme : IsScalarQuadraticExtreme p)
    (hNeg : ∀ z : TorusContact p, ∀ v≠0, torusContactHessian p z.val.val v v<0) :
    4≤Nat.card (TorusContact p) ∧ Function.Injective (contactFiveJet p) := by
  have hG (z : TorusContact p) := torusContact_quadratic_gap hExtreme.2.1 z (hNeg z)
  have hI (z : TorusContact p) := torusContact_isolated_of_quadratic_gap z (hG z)
  have hD (a : TridiskQuadraticCoefficients) (ha : contactFiveJet p a=0) (z : TorusContact p) :=
    angular_bounds_imply_local_domination z.val
      (fun y => contactSlack (eval y.val p))
      (fun y => contactPerturbationCost (eval y.val p) (eval y.val (quadraticCoefficientPolynomial a)))
      (hG z) (torusContact_quadratic_cost ha z)
  exact ⟨four_isolated_torus_contacts_of_local_domination hExtreme hI hD,
    contactFiveJet_injective_of_local_domination hExtreme hD⟩

/-- The same obstruction under the standard nonsingular-Hessian assumption
at all contacts. At a scalar maximum, nonsingularity implies negative
definiteness rather than assuming a separate spectral gap. -/
theorem nonsingularContacts_count_and_fiveJet {p : Polynomial 3}
    (hExtreme : IsScalarQuadraticExtreme p)
    (hNull : ∀ z : TorusContact p, ∀ v,
      (∀ w, torusContactHessian p z.val.val v w=0) → v=0) :
    4≤Nat.card (TorusContact p) ∧ Function.Injective (contactFiveJet p) := by
  refine nondegenerateContacts_count_and_fiveJet hExtreme fun z => ?_
  exact exponentialContactHessian_neg_of_trivial_null _ _
    (torusContact_exp_max hExtreme.2.1 z) (hNull z)

/-- The nondegenerate contact count for an extreme point of the scalar
quadratic unit ball in the standard open-segment sense. -/
theorem scalarExtreme_nonsingularContacts_count_and_fiveJet {p : Polynomial 3}
    (hExtreme : p∈scalarQuadraticBall.extremePoints ℝ)
    (hNull : ∀ z : TorusContact p, ∀ v,
      (∀ w, torusContactHessian p z.val.val v w=0) → v=0) :
    4≤Nat.card (TorusContact p) ∧ Function.Injective (contactFiveJet p) :=
  nonsingularContacts_count_and_fiveJet
    (isScalarQuadraticExtreme_of_mem_extremePoints hExtreme) hNull

end Tridisk.ContactGeometry
