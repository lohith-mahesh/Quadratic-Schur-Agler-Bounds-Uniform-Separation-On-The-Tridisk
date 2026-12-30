import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-! Real-parameter first and second derivatives of complex squared modulus. -/
namespace Tridisk.FreeCoordinate
open Complex
open scoped ComplexConjugate

theorem derivative_normSq {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun θ => Complex.normSq (f θ)) (2 * (conj (f t) * v).re) t := by
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have hp := hc.mul h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp
  convert hr using 1
  · funext a
    simp [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.normSq_eq_conj_mul_self]
  · simp [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.mul_re, Complex.add_re]
    ring

theorem derivative_normSq_second_hasDerivAt {f g j : ℝ → ℂ} {t : ℝ}
    (h₁ : ∀ θ, HasDerivAt f (g θ) θ) (h₂ : HasDerivAt g (j t) t) :
    HasDerivAt (deriv (fun θ => Complex.normSq (f θ)))
      (2 * (conj (g t) * g t + conj (f t) * j t).re) t := by
  have he : deriv (fun θ => Complex.normSq (f θ)) = fun θ => 2 * (conj (f θ) * g θ).re := by
    funext θ
    exact (derivative_normSq (h₁ θ)).deriv
  rw [he]
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h₁ t)
  have hp := hc.mul h₂
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp).const_mul 2
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.reCLM_apply, Function.comp_apply] using hr

theorem derivative_normSq_second {f g j : ℝ → ℂ} {t : ℝ}
    (h₁ : ∀ θ, HasDerivAt f (g θ) θ) (h₂ : HasDerivAt g (j t) t) :
    iteratedDeriv 2 (fun θ => Complex.normSq (f θ)) t =
      2 * (conj (g t) * g t + conj (f t) * j t).re := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  exact (derivative_normSq_second_hasDerivAt h₁ h₂).deriv

end Tridisk.FreeCoordinate
