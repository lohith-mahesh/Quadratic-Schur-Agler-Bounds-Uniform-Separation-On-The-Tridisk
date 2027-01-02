import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

namespace Tridisk.ContactGeometry

open Filter
open scoped Topology

/-- After cancelling the displaced peak's quadratic coefficient, a local
bound at a nondegenerate contact is uniform in nearby angles and parameters.
The vector w solves the angular Hessian equation H(w, ·) = g. -/
theorem secondVariation_local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSymm : ∀ v w, H v w = H w v)
    (w : E) (c C D : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hNeg : ∀ v, H v v / 2 ≤ -c * ‖v‖ ^ 2)
    (F₀ F₁ : E → ℝ) (F₂ : ℝ × E → ℝ)
    (h₀ : ∀ᶠ v in 𝓝 (0 : E), F₀ v ≤ 1 + H v v / 2 + C * ‖v‖ ^ 3)
    (h₁ : ∀ᶠ v in 𝓝 (0 : E), |F₁ v - H w v| ≤ D * ‖v‖ ^ 2)
    (h₂ : ContinuousAt F₂ (0, 0)) (h₂val : F₂ (0, 0) = 2 * H w w)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ × E in 𝓝 (0, 0),
      F₀ z.2 + 2 * z.1 * F₁ z.2 + z.1 ^ 2 * F₂ z ≤ 1 + ε * z.1 ^ 2 := by
  let η : ℝ := min (c / 2) (ε / (8 * ‖w‖ ^ 2 + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : 2 * η ≤ c := by
    have := min_le_left (c / 2) (ε / (8 * ‖w‖ ^ 2 + 1))
    change η ≤ c / 2 at this
    linarith
  have hηε : η * (8 * ‖w‖ ^ 2 + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hNear₂ : ∀ᶠ z in 𝓝 (0, 0), F₂ z < 2 * H w w + η := by
    exact h₂ (Iio_mem_nhds (show F₂ (0,0) < 2 * H w w + η by rw [h₂val]; linarith))
  have hvT : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.continuousAt
  have htT : Tendsto (Prod.fst : ℝ × E → ℝ) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.continuousAt
  have hrv : 0 < η / (2 * (C + 1)) := by positivity
  have hrt : 0 < η / (4 * (D + 1)) := by positivity
  filter_upwards [hvT.eventually h₀, hvT.eventually h₁, hNear₂,
    hvT.eventually (Metric.ball_mem_nhds (0:E) hrv),
    htT.eventually (Metric.ball_mem_nhds (0:ℝ) hrt)] with z hz₀ hz₁ hz₂ hzv hzt
  obtain ⟨t,v⟩ := z
  change F₀ v ≤ 1 + H v v / 2 + C * ‖v‖ ^ 3 at hz₀
  change |F₁ v - H w v| ≤ D * ‖v‖ ^ 2 at hz₁
  change F₂ (t,v) < 2 * H w w + η at hz₂
  change v ∈ Metric.ball (0:E) _ at hzv
  change t ∈ Metric.ball (0:ℝ) _ at hzt
  have hv : ‖v‖ < η / (2 * (C + 1)) := by simpa [Metric.mem_ball,dist_zero_right] using hzv
  have ht : |t| < η / (4 * (D + 1)) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hzt
  have hcub : C * ‖v‖ ^ 3 ≤ η / 2 * ‖v‖ ^ 2 := by
    have hv' := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hv
    have hh : C * ‖v‖ ≤ η / 2 := by nlinarith only [hv', norm_nonneg v]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)]
  have hlin : 2 * t * (F₁ v - H w v) ≤ η / 2 * ‖v‖ ^ 2 := by
    have ht' := (lt_div_iff₀ (by positivity : 0 < 4 * (D+1))).mp ht
    have hh : 2 * |t| * D ≤ η / 2 := by nlinarith only [ht', abs_nonneg t]
    calc
      2 * t * (F₁ v - H w v) ≤ |2 * t * (F₁ v - H w v)| := le_abs_self _
      _ = 2 * |t| * |F₁ v - H w v| := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 2 * |t| * (D * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hz₁ (by positivity)
      _ ≤ η / 2 * ‖v‖ ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)]
  let u : E := v + (2*t) • w
  have hn : ‖v‖ ≤ ‖u‖ + 2 * |t| * ‖w‖ := by
    have he : u - (2*t) • w = v := by simp [u]
    simpa [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      using norm_sub_le u ((2*t) • w)
  have hn2 : ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 8 * t ^ 2 * ‖w‖ ^ 2 := by
    have hn' := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hn', sq_nonneg (‖u‖ - 2 * |t| * ‖w‖), sq_abs t,
      congrArg (· * ‖w‖ ^ 2) (sq_abs t)]
  have hcomplete : H v v / 2 + 2*t*H w v + t^2*(2*H w w) = H u u / 2 := by
    have ho : H v w = H w v := hSymm _ _
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ho]
    ring
  have hacc : η * ‖v‖ ^ 2 ≤ c * ‖u‖ ^ 2 + (η * (8 * ‖w‖ ^ 2)) * t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn2 hη.le,
      mul_le_mul_of_nonneg_right hηc (sq_nonneg ‖u‖)]
  change F₀ v + 2*t*F₁ v + t^2 * F₂ (t,v) ≤ 1 + ε * t^2
  nlinarith only [hz₀,hcub,hlin,hcomplete,hacc,hNeg u,
    mul_le_mul_of_nonneg_left hz₂.le (sq_nonneg t),
    mul_le_mul_of_nonneg_right hηε (sq_nonneg t)]


/-- Pointwise contact neighborhoods give a single parameter neighborhood on
a compact boundary. Away from the contacts, the strict zeroth-order slack
and continuity suffice. -/
theorem secondVariation_uniform_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F₀ F₁ : X → ℝ) (F₂ : ℝ × X → ℝ)
    (h₀ : Continuous F₀) (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (hMax : ∀ x, F₀ x ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hContact : ∀ x, F₀ x = 1 → ∀ᶠ z : ℝ × X in 𝓝 (0,x),
      F₀ z.2 + 2*z.1*F₁ z.2 + z.1^2*F₂ z ≤ 1 + ε*z.1^2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x,
      F₀ x + 2*t*F₁ x + t^2*F₂ (t,x) ≤ 1 + ε*t^2 := by
  have hCont : Continuous (fun z : ℝ × X => F₀ z.2 + 2*z.1*F₁ z.2 + z.1^2*F₂ z) :=
    ((h₀.comp continuous_snd).add
      ((continuous_const.mul continuous_fst).mul (h₁.comp continuous_snd))).add
      ((continuous_fst.pow 2).mul h₂)
  have hAll (x : X) : ∀ᶠ z : ℝ × X in 𝓝 (0,x),
      F₀ z.2 + 2*z.1*F₁ z.2 + z.1^2*F₂ z ≤ 1 + ε*z.1^2 := by
    by_cases hx : F₀ x = 1
    · exact hContact x hx
    · have hx' : F₀ x < 1 := lt_of_le_of_ne (hMax x) hx
      have hn : ∀ᶠ z : ℝ × X in 𝓝 (0,x),
          F₀ z.2 + 2*z.1*F₁ z.2 + z.1^2*F₂ z < 1 := by
        exact (hCont.continuousAt (x := (0,x)))
          (Iio_mem_nhds (show F₀ x + 2 * 0 * F₁ x + (0:ℝ)^2 * F₂ (0,x) < 1 by
            simpa using hx'))
      filter_upwards [hn] with z hz
      exact hz.le.trans (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _)))
  have he := (isCompact_univ : IsCompact (Set.univ : Set X)).eventually_forall_of_forall_eventually
    (P := fun t x => F₀ x + 2*t*F₁ x + t^2*F₂ (t,x) ≤ 1 + ε*t^2)
    (fun x _ => hAll x)
  filter_upwards [he] with t ht x
  exact ht x (Set.mem_univ _)

/-- An approximate scalar unit bound with error o(t²) forces the
quadratic coefficient of a maximizing energy to be nonpositive. -/
theorem secondVariation_coefficient_nonpos (M B C D : ℝ) (hM : 0 ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),
      M + t^2*B + t^3*C + t^4*D ≤ M*(1 + ε*t^2)) :
    B ≤ 0 := by
  by_contra! hB
  let ε : ℝ := B / (2 * (M + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hBelow : M*ε < B := by
    have hden : 0 < 2*(M+1) := by positivity
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith only [hB, mul_nonneg hM hB.le]
  have h1 : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, B+t*C+t^2*D ≤ M*ε := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h ε hε] with t ht hpos
    have ht0 : 0 < t := hpos
    have hp : 0 < t^2 := pow_pos ht0 2
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht]
  have h2 : Tendsto (fun t : ℝ => B+t*C+t^2*D) (𝓝 (0:ℝ)) (𝓝 B) := by
    have hc : Continuous (fun t : ℝ => B+t*C+t^2*D) :=
      (continuous_const.add (continuous_id.mul continuous_const)).add
        ((continuous_id.pow 2).mul continuous_const)
    have hh : Tendsto (fun t : ℝ => B+t*C+t^2*D) (𝓝 (0:ℝ))
        (𝓝 (B+(0:ℝ)*C+(0:ℝ)^2*D)) := hc.continuousAt
    simpa only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using hh
  exact (not_le_of_gt hBelow) (le_of_tendsto (h2.mono_left nhdsWithin_le_nhds) h1)


open scoped ComplexConjugate

def contactRe (u v : ℂ) : ℝ := (v * conj u).re

private theorem contactRe_self (u : ℂ) : contactRe u u = ‖u‖^2 := by
  rw [Complex.sq_norm]
  simp [contactRe, Complex.normSq_apply, Complex.mul_re]

private theorem contactPath_sq (p h k : ℂ) (t : ℝ) :
    ‖p + (t : ℂ)*h + ((t^2 : ℝ) : ℂ)*k‖^2 =
      ‖p‖^2 + 2*t*contactRe p h + t^2 *
        (‖h‖^2 + 2*contactRe p k + 2*t*contactRe h k + t^2*‖k‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    contactRe, Complex.conj_re, Complex.conj_im]
  ring

/-- Algebraic form of the second variation for a maximizing real quadratic
energy and a supporting measure. The corrected path has an approximate
unit bound on the entire compact boundary. Its pointwise contact corrections
store the Hessian contribution `2 g(w)` for a solution `H w = g`. -/
theorem supportingSecondVariation_of_correctedPath
    {X V I : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I]
    (ev : V →ₗ[ℝ] (X → ℂ)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (p h k : V) (z : I → X) (μ σ : I → ℝ)
    (hM : 0 ≤ B p p)
    (hMax : ∀ (q : V) (A : ℝ), 1 ≤ A → (∀ x, ‖ev q x‖^2 ≤ A) → B q q ≤ B p p * A)
    (hSupport : ∀ q, B p q = B p p * ∑ a, μ a * contactRe (ev p (z a)) (ev q (z a)))
    (hTan : ∀ a, contactRe (ev p (z a)) (ev h (z a)) = 0)
    (hCancel : ∀ a, ‖ev h (z a)‖^2 + 2*contactRe (ev p (z a)) (ev k (z a)) = σ a)
    (hPath : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0:ℝ), ∀ x,
      ‖ev (p + t • h + t^2 • k) x‖^2 ≤ 1 + ε*t^2) :
    B h h ≤ B p p * ∑ a, μ a * (‖ev h (z a)‖^2 - σ a) := by
  have hPh : B p h = 0 := by simp [hSupport h,hTan]
  have hExpanded (t : ℝ) :
      B (p + t • h + t^2 • k) (p + t • h + t^2 • k) =
      B p p + t^2*(B h h + 2*B p k) + t^3*(2*B h k) + t^4*B k k := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hSymm h p,hSymm k p,hSymm k h,hPh]
    ring
  have hQuad := secondVariation_coefficient_nonpos (B p p) (B h h + 2*B p k)
    (2*B h k) (B k k) hM (fun ε hε => by
      filter_upwards [hPath ε hε] with t ht
      rw [← hExpanded]
      exact hMax _ _ (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))) ht)
  have hCorr : -(2*B p k) = B p p * ∑ a, μ a * (‖ev h (z a)‖^2 - σ a) := by
    have hh (a : I) : ‖ev h (z a)‖^2 - σ a = -(2*contactRe (ev p (z a)) (ev k (z a))) := by
      linarith only [hCancel a]
    simp only [hSupport k,hh]
    rw [show (∑ a, μ a * -(2 * contactRe (ev p (z a)) (ev k (z a)))) =
        -(2 * ∑ a, μ a * contactRe (ev p (z a)) (ev k (z a))) by
      rw [← neg_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)]
    ring
  linarith only [hQuad,hCorr]

private theorem continuous_contactRe {Y : Type*} [TopologicalSpace Y] {u v : Y → ℂ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun y => contactRe (u y) (v y)) :=
  Complex.continuous_re.comp (hv.mul (continuous_star.comp hu))

/-- The second-variation inequality from finite nondegenerate contact
charts and a supporting Gram energy. The interpolation hypothesis is
surjectivity of evaluation at the contacts; for the manuscript's
four-contact case this can be supplied by affine interpolation. The
correction along the Hessian inverse is written using its solution w,
so no matrix-inverse convention is imposed on the angular chart. -/
theorem supportingSecondVariation_of_contactCharts
    {X V I E : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup V] [Module ℝ V] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ev : V →ₗ[ℝ] (X → ℂ)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hEval : ∀ q, Continuous (ev q))
    (hSymm : ∀ u v, B u v = B v u)
    (p h : V) (z : I → X) (μ : I → ℝ)
    (hScalar : ∀ x, ‖ev p x‖ ≤ 1) (hContact : ∀ a, ‖ev p (z a)‖ = 1)
    (hContacts : ∀ x, ‖ev p x‖ = 1 → ∃ a, z a = x)
    (hInterpol : Function.Surjective (fun q : V => fun a => ev q (z a)))
    (hM : 0 ≤ B p p)
    (hMax : ∀ (q : V) (A : ℝ), 1 ≤ A → (∀ x, ‖ev q x‖^2 ≤ A) → B q q ≤ B p p * A)
    (hSupport : ∀ q, B p q = B p p * ∑ a, μ a * contactRe (ev p (z a)) (ev q (z a)))
    (hTan : ∀ a, contactRe (ev p (z a)) (ev h (z a)) = 0)
    (H : I → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w : I → E)
    (hHsymm : ∀ a v w, H a v w = H a w v)
    (hHneg : ∀ a, ∃ c : ℝ, 0 < c ∧ ∀ v, H a v v / 2 ≤ -c * ‖v‖^2)
    (chart : I → E → X) (disp : I → X → E)
    (hChart₀ : ∀ a, chart a 0 = z a)
    (hDisp : ∀ a, ContinuousAt (disp a) (z a))
    (hDisp₀ : ∀ a, disp a (z a) = 0)
    (hRight : ∀ a x, chart a (disp a x) = x)
    (hChart : ∀ a, ContinuousAt (chart a) 0)
    (hTaylor₀ : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 (0:E),
      ‖ev p (chart a v)‖^2 ≤ 1 + H a v v / 2 + C * ‖v‖^3)
    (hTaylor₁ : ∀ a, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in 𝓝 (0:E),
      |contactRe (ev p (chart a v)) (ev h (chart a v)) - H a (w a) v| ≤ D * ‖v‖^2) :
    B h h ≤ B p p * ∑ a, μ a * (‖ev h (z a)‖^2 - 2*H a (w a) (w a)) := by
  let K (a : I) : ℝ := (2*H a (w a) (w a) - ‖ev h (z a)‖^2) / 2
  obtain ⟨k,hk⟩ := hInterpol (fun a => (K a : ℂ) * ev p (z a))
  have hCancel (a : I) :
      ‖ev h (z a)‖^2 + 2*contactRe (ev p (z a)) (ev k (z a)) = 2*H a (w a) (w a) := by
    have hk' := congrFun hk a
    change ev k (z a) = (K a : ℂ) * ev p (z a) at hk'
    rw [hk']
    have hp' : contactRe (ev p (z a)) ((K a : ℂ) * ev p (z a)) = K a := by
      unfold contactRe
      rw [mul_assoc, Complex.re_ofReal_mul]
      have h1 := contactRe_self (ev p (z a))
      rw [hContact a, one_pow] at h1
      change (ev p (z a) * conj (ev p (z a))).re = 1 at h1
      rw [h1,mul_one]
    rw [hp']
    dsimp [K]
    ring
  refine supportingSecondVariation_of_correctedPath ev B hSymm p h k z μ
    (fun a => 2*H a (w a) (w a)) hM hMax hSupport hTan hCancel ?_
  intro ε hε
  let F₀ (x : X) : ℝ := ‖ev p x‖^2
  let F₁ (x : X) : ℝ := contactRe (ev p x) (ev h x)
  let F₂ (s : ℝ × X) : ℝ :=
    ‖ev h s.2‖^2 + 2*contactRe (ev p s.2) (ev k s.2) +
      2*s.1*contactRe (ev h s.2) (ev k s.2) + s.1^2*‖ev k s.2‖^2
  have hF₀ : Continuous F₀ := (hEval p).norm.pow 2
  have hF₁ : Continuous F₁ := by
    unfold F₁
    exact continuous_contactRe (u := ev p) (v := ev h) (hEval p) (hEval h)
  have hF₂ : Continuous F₂ := by
    have hp₂ := (hEval p).comp (continuous_snd : Continuous (Prod.snd : ℝ × X → X))
    have hh₂ := (hEval h).comp (continuous_snd : Continuous (Prod.snd : ℝ × X → X))
    have hk₂ := (hEval k).comp (continuous_snd : Continuous (Prod.snd : ℝ × X → X))
    unfold F₂
    have ha : Continuous (fun s : ℝ × X => contactRe (ev p s.2) (ev k s.2)) :=
      continuous_contactRe (u := fun s : ℝ × X => ev p s.2) (v := fun s : ℝ × X => ev k s.2) hp₂ hk₂
    have hb : Continuous (fun s : ℝ × X => contactRe (ev h s.2) (ev k s.2)) :=
      continuous_contactRe (u := fun s : ℝ × X => ev h s.2) (v := fun s : ℝ × X => ev k s.2) hh₂ hk₂
    exact (((hh₂.norm.pow 2).add (continuous_const.mul ha)).add
      ((continuous_const.mul continuous_fst).mul hb)).add
      ((continuous_fst.pow 2).mul (hk₂.norm.pow 2))
  have hl (x : X) (hx : F₀ x = 1) : ∀ᶠ s : ℝ × X in 𝓝 (0,x),
      F₀ s.2+2*s.1*F₁ s.2+s.1^2*F₂ s ≤ 1+ε*s.1^2 := by
    have hx' : ‖ev p x‖ = 1 := by
      dsimp [F₀] at hx
      nlinarith only [hx,norm_nonneg (ev p x)]
    obtain ⟨a,rfl⟩ := hContacts x hx'
    obtain ⟨c,hc,hneg⟩ := hHneg a
    obtain ⟨C,hC,hτ₀⟩ := hTaylor₀ a
    obtain ⟨D,hD,hτ₁⟩ := hTaylor₁ a
    let f : ℝ × E → ℝ × X := fun u => (u.1,chart a u.2)
    have hs : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0,0)) (𝓝 (0:E)) :=
      continuous_snd.continuousAt
    have ht : Tendsto (Prod.fst : ℝ × E → ℝ) (𝓝 (0,0)) (𝓝 (0:ℝ)) :=
      continuous_fst.continuousAt
    have hc' : Tendsto (chart a) (𝓝 0) (𝓝 (chart a 0)) := hChart a
    have hf : ContinuousAt f (0,0) := ht.prodMk_nhds (hc'.comp hs)
    have hf₂val : F₂ (f (0,0)) = 2*H a (w a) (w a) := by
      simpa [F₂,f,hChart₀ a] using hCancel a
    have hLocal := secondVariation_local_bound (H a) (hHsymm a) (w a) c C D hc hC hD hneg
      (F₀ ∘ chart a) (F₁ ∘ chart a) (F₂ ∘ f) hτ₀ hτ₁
      (hF₂.continuousAt.comp hf) hf₂val ε hε
    let g : ℝ × X → ℝ × E := fun s => (s.1,disp a s.2)
    have hs' : Tendsto (Prod.snd : ℝ × X → X) (𝓝 (0,z a)) (𝓝 (z a)) :=
      continuous_snd.continuousAt
    have ht' : Tendsto (Prod.fst : ℝ × X → ℝ) (𝓝 (0,z a)) (𝓝 (0:ℝ)) :=
      continuous_fst.continuousAt
    have hd' : Tendsto (disp a) (𝓝 (z a)) (𝓝 (disp a (z a))) := hDisp a
    have hg : ContinuousAt g (0,z a) := ht'.prodMk_nhds (hd'.comp hs')
    have hg' : Tendsto g (𝓝 (0,z a)) (𝓝 (0,0)) := by
      have hgval : g (0,z a) = (0,0) := by simp [g,hDisp₀ a]
      have ht : Tendsto g (𝓝 (0,z a)) (𝓝 (g (0,z a))) := hg
      rwa [hgval] at ht
    filter_upwards [hg'.eventually hLocal] with s hs
    simpa [f,g,hRight a] using hs
  have hUniform := secondVariation_uniform_bound F₀ F₁ F₂ hF₀ hF₁ hF₂
    (fun x => by simpa [F₀] using pow_le_pow_left₀ (norm_nonneg _) (hScalar x) 2)
    ε hε hl
  filter_upwards [hUniform] with t ht x
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply, Complex.real_smul]
  rw [contactPath_sq]
  exact ht x

end Tridisk.ContactGeometry

