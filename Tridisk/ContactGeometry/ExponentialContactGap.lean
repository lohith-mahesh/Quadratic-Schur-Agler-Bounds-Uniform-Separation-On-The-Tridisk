import Tridisk.ContactGeometry.FiniteExponentialRemainder
import Tridisk.ContactGeometry.QuadraticContactGap
import Tridisk.ContactGeometry.ExponentialNullDirection

/-! Strictly negative Hessian implies a quadratic angular contact gap for
finite exponential profiles. -/

namespace Tridisk.ContactGeometry

open Complex Filter
open scoped Topology

theorem exponentialContactGradient_at_max {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (hmax : ∀ x, exponentialContactValue c ω x ≤ exponentialContactValue c ω 0)
    (v : E) : exponentialContactGradient c ω v=0 := by
  let g := exponentialContactPath c ω v 0
  have hm (t : ℝ) : g 0 t≤g 0 0 := by
    dsimp [g]
    rw [exponentialContactPath_zero,exponentialContactPath_zero]
    simpa using hmax (t•v)
  have hd : HasDerivAt (g 0) (g 1 0) 0 := hasDerivAt_curvedJet _ _ _ _ _
  exact (exponentialContactPath_one c ω v 0).symm.trans
    ((show IsLocalMax (g 0) 0 from Eventually.of_forall hm).hasDerivAt_eq_zero hd)

private theorem re_exponential_quadratic_sum {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v : E) :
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

/-- At a maximum of a finite exponential profile, a negative-definite
angular Hessian gives a uniform quadratic slack near zero. -/
theorem exponentialContact_quadratic_gap {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (hmax : ∀ x, exponentialContactValue c ω x ≤ exponentialContactValue c ω 0)
    (hNeg : ∀ x≠0, exponentialContactHessian c ω x x<0)
    (hSphere : (Metric.sphere (0:E) 1).Nonempty) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ v in 𝓝 (0:E), d*‖v‖^2≤
      exponentialContactValue c ω 0 - exponentialContactValue c ω v := by
  let Q (x : E) := -exponentialContactHessian c ω x x / 2
  have hω (i : ι) : Continuous (ω i) := (ω i).continuous_of_finiteDimensional
  have hC : Continuous Q := by
    dsimp only [Q,exponentialContactHessian]
    have ht (i : ι) : Continuous (fun x => (c i * ω i x * ω i x).re) :=
      Complex.continuous_re.comp ((continuous_const.mul (hω i)).mul (hω i))
    exact (continuous_finset_sum _ (fun i _ => ht i)).neg.div_const _
  have hScale (t : ℝ) (v : E) : Q (t•v)=t^2*Q v := by
    have h : exponentialContactHessian c ω (t•v) (t•v)=
        t^2*exponentialContactHessian c ω v v := by
      unfold exponentialContactHessian
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, Complex.real_smul]
      rw [← Complex.re_ofReal_mul]
      congr 1
      push_cast
      ring
    unfold Q
    rw [h]
    ring
  have hPos (x : E) (hx : x≠0) : 0<Q x := by dsimp [Q]; linarith [hNeg x hx]
  obtain ⟨b,hb,hB⟩ := homogeneousQuadratic_uniform_positive Q hC hScale hPos hSphere
  obtain ⟨C,hC,hRem⟩ := finite_exponential_quadratic_remainder c ω
  refine quadratic_gap_of_cubic_error _ b C hb hC fun v hv => ?_
  have hRe := (Complex.re_le_norm _).trans (hRem v hv)
  rw [Complex.sub_re,Complex.re_sum,re_exponential_quadratic_sum,
    exponentialContactGradient_at_max c ω hmax v,add_zero] at hRe
  change exponentialContactValue c ω v -
    (exponentialContactValue c ω 0 + exponentialContactHessian c ω v v / 2) ≤ _ at hRe
  have H := hB v
  dsimp [Q] at H
  linarith only [hRe,H]

/-- The angular Hessian is nonpositive at a maximum, including before any
nondegeneracy assumption is imposed. -/
theorem exponentialContactHessian_nonpos_at_max {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (hmax : ∀ x, exponentialContactValue c ω x≤exponentialContactValue c ω 0)
    (w : E) : exponentialContactHessian c ω w w≤0 := by
  let g := exponentialContactPath c ω w 0
  have hm (t : ℝ) : g 0 t≤g 0 0 := by
    dsimp [g]
    rw [exponentialContactPath_zero,exponentialContactPath_zero]
    simpa using hmax (t•w)
  have h := topDerivative_nonpos_at_maximum g 2 (by decide)
    (fun m t => hasDerivAt_curvedJet _ _ _ m t) hm (by
      intro m hp hb
      have h1 : m=1 := by omega
      subst m
      exact (exponentialContactPath_one c ω w 0).trans (exponentialContactGradient_at_max c ω hmax w))
  simpa [g,exponentialContactPath_two,exponentialContactGradient_at_max c ω hmax 0] using h

/-- A seminegative symmetric Hessian with trivial null space is strictly
negative definite. This states the usual nondegeneracy condition, without
building any quantitative spectral bound into the hypothesis. -/
theorem exponentialContactHessian_neg_of_trivial_null {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (hmax : ∀ x, exponentialContactValue c ω x≤exponentialContactValue c ω 0)
    (hNull : ∀ v, (∀ w, exponentialContactHessian c ω v w=0) → v=0) :
    ∀ v≠0, exponentialContactHessian c ω v v<0 := by
  let H := exponentialContactHessian c ω
  have hSymm (u w : E) : H u w=H w u := exponentialContactHessian_symm _ _ _ _
  have hAddR (u v w : E) : H u (v+w)=H u v+H u w :=
    (exponentialContactHessianLinear c ω u).map_add _ _
  have hScaleR (t : ℝ) (u w : E) : H u (t•w)=t*H u w :=
    (exponentialContactHessianLinear c ω u).map_smul _ _
  have hAddL (u v w : E) : H (u+v) w=H u w+H v w := by
    rw [hSymm (u+v) w,hAddR,hSymm w u,hSymm w v]
  have hScaleL (t : ℝ) (u w : E) : H (t•u) w=t*H u w := by
    rw [hSymm (t•u) w,hScaleR,hSymm w u]
  have hNonpos (u : E) : H u u≤0 := exponentialContactHessian_nonpos_at_max c ω hmax u
  intro v hv
  by_contra! hn
  have hvv : H v v=0 := le_antisymm (hNonpos v) hn
  apply hv (hNull v ?_)
  intro w
  let f (t : ℝ) := (2*H v w)*t+t^2*H w w
  have hm : IsLocalMax f 0 := Eventually.of_forall fun t => by
    have h := hNonpos (v+t•w)
    simp only [hAddL,hAddR,hScaleL,hScaleR,hvv,hSymm w v] at h
    dsimp [f]
    nlinarith only [h]
  have hd : HasDerivAt f (2*H v w) 0 := by
    simpa [f] using (((hasDerivAt_id (0:ℝ)).const_mul (2*H v w)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (H w w)))
  have h := hm.hasDerivAt_eq_zero hd
  linarith

end Tridisk.ContactGeometry
