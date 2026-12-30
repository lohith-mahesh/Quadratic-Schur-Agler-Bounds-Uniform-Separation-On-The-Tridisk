import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Taylor bounds for finite harmonic sums along angular directions.
The real projection permits the exact factorial in the Lagrange remainder. -/

namespace Tridisk.ContactGeometry

open scoped ComplexConjugate
open Set

theorem cubicTaylor_remainder (g : ℕ → ℝ → ℝ) (C t : ℝ) (ht : 0 < t)
    (hd : ∀ m x, HasDerivAt (g m) (g (m+1) x) x)
    (hC : ∀ x ∈ Icc (0 : ℝ) t, |g 4 x| ≤ C) :
    |g 0 t - (g 0 0 + g 1 0 * t + g 2 0 * t^2 / 2 + g 3 0 * t^3 / 6)|
      ≤ C * t^4 / 24 := by
  let s := Icc (0 : ℝ) t
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc ht
  have hwithin (m : ℕ) : EqOn (iteratedDerivWithin m (g 0) s) (g m) s := by
    induction m with
    | zero => simp [iteratedDerivWithin_zero, EqOn]
    | succ m hm =>
      intro x hx
      rw [iteratedDerivWithin_succ]
      exact (((hd m x).hasDerivWithinAt).congr hm (hm hx)).derivWithin (hs x hx)
  have hdw (m : ℕ) (x : ℝ) (hx : x ∈ s) :
      HasDerivWithinAt (iteratedDerivWithin m (g 0) s) (g (m+1) x) s x :=
    ((hd m x).hasDerivWithinAt).congr (hwithin m) (hwithin m hx)
  have hc : ContDiffOn ℝ (↑(3 : ℕ)) (g 0) s := by
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 3) hs]
    exact ⟨fun m _ x hx => (hdw m x hx).continuousWithinAt,
      fun m _ x hx => (hdw m x hx).differentiableWithinAt⟩
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 3 (g 0) s) (Ioo 0 t) :=
    fun x hx => (hdw 3 x (Ioo_subset_Icc_self hx)).differentiableWithinAt.mono
      Ioo_subset_Icc_self
  obtain ⟨y, hy, hyEq⟩ := taylor_mean_remainder_lagrange (n := 3) ht hc hdiff
  have h0 : 0 ∈ s := ⟨le_rfl, ht.le⟩
  have hTaylor : taylorWithinEval (g 0) 3 s 0 t =
      g 0 0 + g 1 0 * t + g 2 0 * t^2 / 2 + g 3 0 * t^3 / 6 := by
    rw [taylor_within_apply]
    simp only [taylorCoeffWithin, sub_zero, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, smul_eq_mul, hwithin _ h0]
    norm_num [Nat.factorial]
    ring
  rw [hTaylor] at hyEq
  rw [hyEq, hwithin 4 (Ioo_subset_Icc_self hy), sub_zero]
  norm_num [Nat.factorial]
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC y (Ioo_subset_Icc_self hy)) (by positivity)) (by norm_num)

variable {ι : Type*} [Fintype ι]

/-- Derivative family of a real finite Fourier sum. -/
noncomputable def harmonicDerivative (c : ι → ℂ) (w : ι → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j, ((((w j : ℂ) * Complex.I)^m * c j) *
    Complex.exp (((w j : ℂ) * Complex.I) * t)).re

theorem hasDerivAt_harmonicDerivative (c : ι → ℂ) (w : ι → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (harmonicDerivative c w m) (harmonicDerivative c w (m+1) t) t := by
  unfold harmonicDerivative
  apply HasDerivAt.sum
  intro j _
  let z : ℂ := (w j : ℂ) * Complex.I
  have h₁ := (Complex.hasDerivAt_exp (z * t)).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul z)
  have h₂ := (h₁.const_mul (z^m * c j)).real_of_complex
  convert h₂ using 1
  change (z^(m+1) * c j * Complex.exp (z*t)).re = _
  rw [pow_succ]
  congr 1
  ring

theorem abs_harmonicDerivative_four (c : ι → ℂ) (w : ι → ℝ) (t F : ℝ)
    (hw : ∀ j, |w j| ≤ F) :
    |harmonicDerivative c w 4 t| ≤ (∑ j, ‖c j‖) * F^4 := by
  unfold harmonicDerivative
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, show ((w j : ℂ) * Complex.I) * (t : ℂ) =
      ((t*w j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  gcongr
  exact hw j

end Tridisk.ContactGeometry

