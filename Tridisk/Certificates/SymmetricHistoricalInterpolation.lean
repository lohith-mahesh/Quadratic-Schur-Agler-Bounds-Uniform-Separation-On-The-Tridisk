
import Tridisk.Certificates.SymmetricLargeInterpolation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv

/-! The signed Cayley derivative and tensor secant remainder used in the
manuscript's original large-mean symmetric cover. -/
namespace Tridisk.SymmetricLarge.HistoricalError

open scoped Topology
open Set

private noncomputable def den (s u : ℝ) : ℂ :=
  1 - (u : ℂ) * ((s : ℂ) * Complex.I)

private theorem den_ne_zero (s u : ℝ) : den s u ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  simp [den, Complex.mul_re, Complex.mul_im] at H

private theorem den_deriv (s u : ℝ) :
    HasDerivAt (den s) (-((s : ℂ)*Complex.I)) u := by
  simpa [den] using (hasDerivAt_const u (1:ℂ)).sub
    ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const ((s:ℂ)*Complex.I))

private theorem cayley_as_two_sub (s u : ℝ) (hs : s=1 ∨ s = -1) :
    cayley s u = (2*(s : ℂ))/den s u - (s:ℂ) := by
  apply eq_sub_iff_add_eq.mpr
  apply (eq_div_iff (den_ne_zero s u)).mpr
  apply Complex.ext <;>
    simp [cayley, den, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  all_goals
    rcases hs with rfl | rfl <;>
      norm_num <;> field_simp <;> ring

/-- The two signs give the usual Cayley phases, i.e. s(1+siu)/(1−siu). -/
theorem cayley_mobius (s u : ℝ) (hs : s=1 ∨ s = -1) :
    cayley s u = (s : ℂ) * ((1+(u:ℂ)*((s:ℂ)*Complex.I))/den s u) := by
  rw [cayley_as_two_sub s u hs]
  unfold den
  have hn := den_ne_zero s u
  change (1-(u:ℂ)*((s:ℂ)*Complex.I)) ≠ 0 at hn
  field_simp
  ring

theorem cayley_norm_one (s u : ℝ) (hs : s=1 ∨ s = -1) : ‖cayley s u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases hs with rfl | rfl <;>
    simp [cayley] <;> field_simp <;> ring

private theorem den_norm (s u : ℝ) (hs : s=1 ∨ s = -1) :
    ‖den s u‖ = Real.sqrt (1+u^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  rcases hs with rfl | rfl <;> simp [den,Complex.mul_re,Complex.mul_im] <;> ring

private noncomputable def ED (s u : ℝ) : ℂ := (2*Complex.I)/(den s u)^2
private noncomputable def ED2 (s u : ℝ) : ℂ := (-4*(s:ℂ))/(den s u)^3

private theorem cayley_derivative (s u : ℝ) (hs : s=1 ∨ s = -1) :
    HasDerivAt (cayley s) (ED s u) u := by
  have hE : cayley s = fun u => (2*(s:ℂ))/den s u - (s:ℂ) :=
    funext fun x => cayley_as_two_sub s x hs
  rw [hE]
  convert (((hasDerivAt_const u (2*(s:ℂ))).div (den_deriv s u) (den_ne_zero s u)).sub_const (s:ℂ)) using 1
  unfold ED
  rcases hs with rfl | rfl <;> push_cast <;> ring

private theorem cayley_derivative_second (s u : ℝ) :
    HasDerivAt (ED s) (ED2 s u) u := by
  have hD := den_deriv s u
  have hSq : HasDerivAt (fun x => den s x ^ 2) (2*den s u*(-((s:ℂ)*Complex.I))) u := by
    convert hD.mul hD using 1 <;> ring
  have hn := den_ne_zero s u
  unfold ED ED2
  convert ((hasDerivAt_const u (2*Complex.I)).div hSq (pow_ne_zero 2 hn)) using 1
  field_simp
  ring_nf
  rw [show Complex.I ^ 2 = -1 by simpa [pow_two] using Complex.I_mul_I]
  ring

/-- Exact second derivative norm, equivalently 4/(1+u²)^(3/2). -/
theorem cayley_second_deriv_norm (s u : ℝ) (hs : s=1 ∨ s = -1) :
    ‖deriv (deriv (cayley s)) u‖ = 4 / (Real.sqrt (1+u^2))^3 := by
  have hD : deriv (cayley s) = ED s :=
    funext fun x => (cayley_derivative s x hs).deriv
  rw [hD, (cayley_derivative_second s u).deriv, ED2, norm_div, norm_pow, den_norm s u hs]
  rcases hs with rfl | rfl <;> norm_num [norm_mul]

theorem cayley_second_deriv_norm_le (s u : ℝ) (hs : s=1 ∨ s = -1) :
    ‖deriv (deriv (cayley s)) u‖ ≤ 4 := by
  rw [cayley_second_deriv_norm s u hs]
  have hS : 1 ≤ Real.sqrt (1+u^2) := by
    have hh := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg u))
    simpa using hh
  have hPow : 1 ≤ Real.sqrt (1+u^2)^3 := one_le_pow₀ hS
  exact div_le_self (by norm_num) hPow


/-- Convexification of f by Mx²/2 gives the one-dimensional upper
secant error M(b−a)²/8. Only the lower bound on f'' is needed. -/
theorem secant_upper_bound {f f₁ f₂ : ℝ → ℝ} {M a b x : ℝ}
    (hM : 0 ≤ M) (hax : a ≤ x) (hxb : x ≤ b)
    (h₁ : ∀ y, HasDerivAt f (f₁ y) y)
    (h₂ : ∀ y, HasDerivAt f₁ (f₂ y) y)
    (hLower : ∀ y ∈ Icc a b, -M ≤ f₂ y) :
    f x ≤ max (f a) (f b) + M*(b-a)^2/8 := by
  rcases eq_or_lt_of_le (hax.trans hxb) with hab | hab
  · subst b
    have hx : x = a := le_antisymm hxb hax
    subst x
    simp
  let g (y : ℝ) := f y + (M/2)*y^2
  let g₁ (y : ℝ) := f₁ y + M*y
  have hg₁ (y : ℝ) : HasDerivAt g (g₁ y) y := by
    convert (h₁ y).add ((hasDerivAt_pow 2 y).const_mul (M/2)) using 1
    dsimp [g₁]
    norm_num
    ring
  have hg₂ (y : ℝ) : HasDerivAt g₁ (f₂ y+M) y := by
    simpa [g₁] using (h₂ y).add ((hasDerivAt_id y).const_mul M)
  have hg : ConvexOn ℝ (Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (continuous_iff_continuousAt.mpr (fun y => (hg₁ y).continuousAt)).continuousOn
      (fun y _ => (hg₁ y).hasDerivWithinAt) (fun y _ => (hg₂ y).hasDerivWithinAt)
    intro y hy
    linarith [hLower y (interior_subset hy)]
  let q := (x-a)/(b-a)
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
  have hq₁ : q ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hre : (1-q)*a + q*b = x := by
    dsimp [q]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hJ : g x ≤ (1-q)*g a + q*g b := by
    rw [← hre]
    simpa only [smul_eq_mul] using
      hg.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
        (sub_nonneg.mpr hq₁) hq₀ (show (1-q)+q = 1 by ring)
  have hw : (1-q)*f a + q*f b ≤ max (f a) (f b) := by
    calc
      _ ≤ (1-q)*max (f a) (f b)+q*max (f a) (f b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hq₁))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hq₀)
      _ = _ := by ring
  have hV : (1-q)*a^2 + q*b^2 - x^2 = q*(1-q)*(b-a)^2 := by rw [← hre]; ring
  have hQ : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  have hError : (M/2) * ((1-q)*a^2+q*b^2-x^2) ≤ M*(b-a)^2/8 := by
    rw [hV]
    have h := mul_le_mul_of_nonneg_right hQ
      (show 0 ≤ (M/2)*(b-a)^2 from mul_nonneg (by positivity) (sq_nonneg _))
    nlinarith only [h]
  dsimp only [g] at hJ
  nlinarith only [hJ,hw,hError]


/-- Real test functional on a signed Cayley rectangle, in the order
(c, L₁, H, K). -/
noncomputable def objective (C : Fin 4 → ℂ) (s t u : ℝ) : ℝ :=
  (C 0+C 1*(t:ℂ)+C 2*(t:ℂ)^2+C 3*((1-t^2 : ℝ):ℂ)*cayley s u).re

private noncomputable def TD (C : Fin 4 → ℂ) (s u t : ℝ) : ℝ :=
  (C 1).re + 2*(C 2 - C 3*cayley s u).re*t
private noncomputable def TD2 (C : Fin 4 → ℂ) (s u : ℝ) : ℝ :=
  2*(C 2 - C 3*cayley s u).re
private noncomputable def UD (C : Fin 4 → ℂ) (s t u : ℝ) : ℝ :=
  (C 3*((1-t^2 : ℝ):ℂ)*ED s u).re
private noncomputable def UD2 (C : Fin 4 → ℂ) (s t u : ℝ) : ℝ :=
  (C 3*((1-t^2 : ℝ):ℂ)*ED2 s u).re

private theorem obj_t_derivative (C : Fin 4 → ℂ) (s u t : ℝ) :
    HasDerivAt (fun t => objective C s t u) (TD C s u t) t := by
  have he : (fun t => objective C s t u) =
      fun t => (C 0+C 3*cayley s u).re+(C 1).re*t+(C 2-C 3*cayley s u).re*t^2 := by
    funext x
    unfold objective
    simp [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im]
    ring
  rw [he]
  have h₁ := (hasDerivAt_const t (C 0+C 3*cayley s u).re).add
    ((hasDerivAt_id t).const_mul (C 1).re)
  have h₂ := (hasDerivAt_pow 2 t).const_mul (C 2-C 3*cayley s u).re
  convert h₁.add h₂ using 1
  norm_num [TD]
  ring

private theorem obj_t_derivative_second (C : Fin 4 → ℂ) (s u t : ℝ) :
    HasDerivAt (TD C s u) (TD2 C s u) t := by
  change HasDerivAt (fun x => (C 1).re+2*(C 2-C 3*cayley s u).re*x) _ t
  simpa [TD2] using
    (hasDerivAt_const t (C 1).re).add ((hasDerivAt_id t).const_mul (2*(C 2-C 3*cayley s u).re))

private theorem obj_u_derivative (C : Fin 4 → ℂ) (s t u : ℝ) (hs : s=1 ∨ s = -1) :
    HasDerivAt (objective C s t) (UD C s t u) u := by
  have h₁ := hasDerivAt_const u (C 0+C 1*(t:ℂ)+C 2*(t:ℂ)^2)
  have h₂ := (cayley_derivative s u hs).const_mul (C 3*((1-t^2 : ℝ):ℂ))
  unfold objective UD
  simpa only [Function.comp_def, Complex.reCLM_apply, zero_add] using
    HasFDerivAt.comp_hasDerivAt u Complex.reCLM.hasFDerivAt (h₁.add h₂)

private theorem obj_u_derivative_second (C : Fin 4 → ℂ) (s t u : ℝ) :
    HasDerivAt (UD C s t) (UD2 C s t u) u := by
  have h := (cayley_derivative_second s u).const_mul (C 3*((1-t^2 : ℝ):ℂ))
  unfold UD UD2
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    HasFDerivAt.comp_hasDerivAt u Complex.reCLM.hasFDerivAt h

private theorem bound_TD2 (C : Fin 4 → ℂ) (S s u : ℝ) (hs : s=1 ∨ s = -1)
    (hH : ‖C 2‖ ≤ S) (hK : ‖C 3‖ ≤ (5/4)*S) :
    |TD2 C s u| ≤ (9/2)*S := by
  have hE := cayley_norm_one s u hs
  have hre := Complex.abs_re_le_norm (C 2-C 3*cayley s u)
  have hN := norm_sub_le (C 2) (C 3*cayley s u)
  rw [norm_mul,hE,mul_one] at hN
  unfold TD2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hre,hN,hH,hK]

private theorem bound_UD2 (C : Fin 4 → ℂ) (S s t u : ℝ) (hs : s=1 ∨ s = -1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hK : ‖C 3‖ ≤ (5/4)*S) :
    |UD2 C s t u| ≤ 5*S := by
  have hd : deriv (cayley s) = ED s := funext fun x => (cayley_derivative s x hs).deriv
  have hE := cayley_second_deriv_norm_le s u hs
  rw [hd, (cayley_derivative_second s u).deriv] at hE
  have ht2 : t^2 ≤ 1 := by simpa using (sq_le_sq₀ ht₀ zero_le_one).mpr ht₁
  have hR : 0 ≤ 1-t^2 := sub_nonneg.mpr ht2
  have hR' : 1-t^2 ≤ 1 := by linarith [sq_nonneg t]
  have hM : ‖C 3‖*(1-t^2) ≤ (5/4)*S := by
    calc
      _ ≤ ‖C 3‖*1 := mul_le_mul_of_nonneg_left hR' (norm_nonneg _)
      _ ≤ _ := by simpa using hK
  have hn : 0 ≤ (5/4)*S := le_trans (norm_nonneg _) hK
  unfold UD2
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  exact (mul_le_mul hM hE (norm_nonneg _) hn).trans_eq (by ring)

/-- Uniform t-second-derivative bound from the two coefficient budgets. -/
theorem objective_tt_bound (C : Fin 4 → ℂ) (S s t u : ℝ) (hs : s=1 ∨ s = -1)
    (hH : ‖C 2‖ ≤ S) (hK : ‖C 3‖ ≤ (5/4)*S) :
    |deriv (deriv (fun t => objective C s t u)) t| ≤ (9/2)*S := by
  rw [show deriv (fun t => objective C s t u) = TD C s u from
    funext fun x => (obj_t_derivative C s u x).deriv, (obj_t_derivative_second C s u t).deriv]
  exact bound_TD2 C S s u hs hH hK

/-- Uniform u-second-derivative bound, valid whenever 0 ≤ t ≤ 1. -/
theorem objective_uu_bound (C : Fin 4 → ℂ) (S s t u : ℝ) (hs : s=1 ∨ s = -1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hK : ‖C 3‖ ≤ (5/4)*S) :
    |deriv (deriv (objective C s t)) u| ≤ 5*S := by
  rw [show deriv (objective C s t) = UD C s t from
    funext fun x => (obj_u_derivative C s t x hs).deriv, (obj_u_derivative_second C s t u).deriv]
  exact bound_UD2 C S s t u hs ht₀ ht₁ hK


noncomputable def cornerMax (C : Fin 4 → ℂ) (s a b c d : ℝ) : ℝ :=
  max (max (objective C s a c) (objective C s a d))
      (max (objective C s b c) (objective C s b d))

/-- The derivative-based rectangle bound in the manuscript's historical
checker: a corner maximum plus 9/16 S Δt² + 5/8 S Δu². No use is made of
the alternative Bernstein cover. -/
theorem derivative_rectangle_error (C : Fin 4 → ℂ) (S s a b c d t u : ℝ)
    (hS : 0 ≤ S) (hs : s=1 ∨ s = -1) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hat : a ≤ t) (htb : t ≤ b) (hcu : c ≤ u) (hud : u ≤ d)
    (hH : ‖C 2‖ ≤ S) (hK : ‖C 3‖ ≤ (5/4)*S) :
    objective C s t u ≤ cornerMax C s a b c d +
      S*((9/16)*(b-a)^2 + (5/8)*(d-c)^2) := by
  have ht := secant_upper_bound (M := (9/2)*S) (by positivity) hat htb
    (obj_t_derivative C s u) (obj_t_derivative_second C s u)
    (fun _ _ => (abs_le.mp (bound_TD2 C S s u hs hH hK)).1)
  have hu (r : ℝ) (hr : a ≤ r) (hr' : r ≤ b) :
      objective C s r u ≤ max (objective C s r c) (objective C s r d) +
        (5*S)*(d-c)^2/8 :=
    secant_upper_bound (M := 5*S) (by positivity) hcu hud
      (fun y => obj_u_derivative C s r y hs) (obj_u_derivative_second C s r)
      (fun y _ => (abs_le.mp (bound_UD2 C S s r y hs (ha.trans hr) (hr'.trans hb) hK)).1)
  have hC : max (objective C s a u) (objective C s b u) ≤
      cornerMax C s a b c d + (5*S)*(d-c)^2/8 := by
    refine max_le ?_ ?_
    · exact (hu a le_rfl (hat.trans htb)).trans (add_le_add_right (le_max_left _ _) _)
    · exact (hu b (hat.trans htb) le_rfl).trans (add_le_add_right (le_max_right _ _) _)
  exact ht.trans (calc
    _ ≤ (cornerMax C s a b c d + (5*S)*(d-c)^2/8) + ((9/2)*S)*(b-a)^2/8 :=
      add_le_add_right hC _
    _ = _ := by ring)

end Tridisk.SymmetricLarge.HistoricalError

