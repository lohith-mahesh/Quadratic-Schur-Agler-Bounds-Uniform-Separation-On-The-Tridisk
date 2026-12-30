import Tridisk.ContactGeometry.TorusAngularExponential
import Tridisk.ContactGeometry.ExponentialNullDirection
import Tridisk.Foundations.Norms
import Mathlib.Tactic.Push

/-! The necessary null-direction jet conditions for the actual torus
profile of a polynomial. Frequencies come from its finite monomial support. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ComplexConjugate


noncomputable def torusContactHessian {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v w : Fin d → ℝ) : ℝ :=
  exponentialContactHessian (torusPhasePairCoefficient p z) (torusPhasePairFrequency p) v w

theorem torusContactHessian_symm {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v w : Fin d → ℝ) : torusContactHessian p z v w = torusContactHessian p z w v :=
  exponentialContactHessian_symm _ _ _ _

noncomputable def torusContactHessianLinear {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  exponentialContactHessianLinear (torusPhasePairCoefficient p z) (torusPhasePairFrequency p) v

theorem torusContactHessianLinear_apply {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v w : Fin d → ℝ) : torusContactHessianLinear p z v w = torusContactHessian p z v w :=
  rfl

noncomputable def torusContactCubic {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  exponentialContactCubic (torusPhasePairCoefficient p z) (torusPhasePairFrequency p) v

noncomputable def torusContactQuartic {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) : ℝ :=
  exponentialContactQuartic (torusPhasePairCoefficient p z) (torusPhasePairFrequency p) v

/-- These are the second, third and fourth derivatives of the actual
angular line profile. In particular the Hessian and cubic jets above
are the symmetric multilinear forms corresponding to their diagonals. -/
theorem torusContact_lineDerivatives {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) :
    let f (t : ℝ) := ‖eval (fun i => z i * exp (((t*v i : ℝ):ℂ)*I)) p‖^2
    iteratedDeriv 2 f 0 = torusContactHessian p z v v ∧
      iteratedDeriv 3 f 0 = torusContactCubic p z v v ∧
      iteratedDeriv 4 f 0 = torusContactQuartic p z v := by
  let c := torusPhasePairCoefficient p z
  let ω := torusPhasePairFrequency p
  let g := exponentialContactPath c ω v 0
  have hline :
      (fun t : ℝ => ‖eval (fun i => z i*exp (((t*v i : ℝ):ℂ)*I)) p‖^2) = g 0 := by
    funext t
    rw [show g 0 t = exponentialContactValue c ω (t • v + t^2 • (0 : Fin d → ℝ))
      from exponentialContactPath_zero _ _ _ _ _]
    dsimp only [c,ω,exponentialContactValue]
    rw [torusAngularProfile_eq_exponential]
    simp [Pi.smul_apply,smul_eq_mul]
  have hd (m : ℕ) : iteratedDeriv m (g 0) = g m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [iteratedDeriv_succ,hm]
      funext t
      exact (hasDerivAt_curvedJet c (fun j => ω j v) (fun j => ω j 0) m t).deriv
  simp only [hline,hd]
  exact ⟨by simp [g,exponentialContactPath_two,torusContactHessian,exponentialContactGradient,c,ω],
    by simp [g,exponentialContactPath_three,torusContactCubic,exponentialContactHessian,c,ω],
    by simp [g,exponentialContactPath_four,torusContactQuartic,exponentialContactHessian,c,ω]⟩

/-- Necessary cubic and fourth-order constraints at a torus contact in a
Hessian-null direction, expressed as the quadratic form of the block. -/
theorem torusContact_nullDirection_condition {d : ℕ} (p : Polynomial d) (z : Torus d)
    (h : ∀ x : Torus d, ‖eval x.val p‖ ≤ ‖eval z.val p‖)
    (v : Fin d → ℝ) (hv : ∀ w, torusContactHessian p z.val v w = 0) :
    torusContactCubic p z.val v v = 0 ∧
      ∀ w : Fin d → ℝ, ∀ s : ℝ, 0 ≤ -torusContactHessian p z.val w w -
        s * torusContactCubic p z.val v w - s^2 * torusContactQuartic p z.val v / 12 := by
  refine exponentialContact_nullDirection_condition _ _ v (fun x => ?_) hv
  unfold exponentialContactValue
  rw [torusAngularProfile_eq_exponential,torusAngularProfile_eq_exponential]
  let y : Torus d := ⟨fun i => z.val i * exp ((x i : ℂ)*I), fun i => by
    rw [norm_mul,z.property i,norm_exp_ofReal_mul_I,mul_one]⟩
  simp only [Pi.zero_apply,ofReal_zero,zero_mul,exp_zero,mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (h y) 2

end Tridisk.ContactGeometry

