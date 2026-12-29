import Tridisk.Homogeneous.BalancedAngularReduction
import Tridisk.Homogeneous.BalancedZeroPhase
import Tridisk.Homogeneous.EquilateralOrbit
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! Recover the exact equilateral polynomial from a rigid balanced
normal form, including its independent coordinate phases. -/

namespace Tridisk

open scoped ENNReal
open ComplexConjugate
open Certificates.BalancedPlane

def IsEquilateralOrbit (p : Polynomial 3) : Prop :=
  ∃ (c : ℂ) (r : Fin 3 → ℂ), c ≠ 0 ∧ (∀ j, ‖r j‖ = 1) ∧
    p = MvPolynomial.C c * coordinateScale r equilateralPolynomial

private theorem planeForm_unit_weight (θ : ℝ) (l : ℂ) (z : Fin 3 → ℂ) :
    planeForm θ 1 l z = F 0 0 z + l*V z := by
  have hc : (Real.cos θ : ℂ)^2+(Real.sin θ : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h0 := F_tan_half 0 0 (by norm_num) (by norm_num) z
  simp only [zero_div, Real.tan_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero,
    Complex.ofReal_one, one_mul, zero_mul, add_zero, zero_add,neg_zero,mul_zero, Complex.exp_zero] at h0
  rw [h0]
  unfold planeForm planeU planeV
  let U := (Real.sqrt (1/6):ℂ)*(2*z 0-(z 1+z 2))
  let V' := (Real.sqrt (1/2):ℂ)*(z 1-z 2)
  change (1/3 : ℂ)*(((Real.cos θ:ℂ)*U+(Real.sin θ:ℂ)*V')^2+
      1*(-((Real.sin θ:ℂ)*U)+(Real.cos θ:ℂ)*V')^2)+l*V z =
      (1/3 : ℂ)*(U^2+V'^2)+l*V z
  linear_combination ((U^2+V'^2)/3)*hc

/-- Once the balanced phase parameters are rigid, undo the rephasing
and identify the normalized polynomial exactly. -/
theorem balanced_rigid_form_recovers_orbit (p : Polynomial 3) (phase : Fin 3 → ℂ)
    (hphase : ∀ j, ‖phase j‖ = 1) (η : ℂ) (hη : ‖η‖ = 1) (θ : ℝ)
    (h : ∀ z : Torus 3, MvPolynomial.eval (fun j => phase j * z.val j) p =
      η * planeForm θ 1 (lambdaStar : ℂ) z.val) :
    IsEquilateralOrbit p ∧ polydiskNorm p = ENNReal.ofReal rho := by
  let c : ℂ := η * ((1/(3*(alpha+1)) : ℝ) : ℂ)
  have hpos : 0 < 3*(alpha+1) := by linarith [alpha_bounds.1]
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · intro h
      simp [h] at hη
    · exact Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hpos).ne'
  have he : coordinateScale phase p = MvPolynomial.C c * equilateralPolynomial := by
    apply polynomial_eq_of_torus_eval_eq
    intro z
    rw [eval_coordinateScale, h, planeForm_unit_weight, F_zero_phase_equilateral,
      map_mul, MvPolynomial.eval_C, equilateralPolynomial, eval_symmetricCoefficients]
    dsimp [c]
    ring
  let r (j : Fin 3) := conj (phase j)
  have hr : ∀ j, ‖r j‖ = 1 := by
    intro j
    change ‖conj (phase j)‖ = 1
    rw [Complex.norm_conj, hphase]
  refine ⟨⟨c,r,hc,hr,?_⟩,?_⟩
  · have hprod : (fun j => r j * phase j) = (1 : Fin 3 → ℂ) := by
      funext j
      change conj (phase j)*phase j = 1
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hphase]
      norm_num
    have H := congrArg (coordinateScale r) he
    rw [coordinateScale_comp,hprod,coordinateScale_one,map_mul,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes,MvPolynomial.algebraMap_eq] at H
    exact H
  · have hn : ‖c‖ = 1/(3*(alpha+1)) := by
      dsimp only [c]
      rw [norm_mul,hη,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hpos)]
    rw [← polydiskNorm_coordinateRotation p phase hphase, he, polydiskNorm_const_mul,
      polydiskNorm_eq_torusNorm, equilateralPolynomial_torusNorm, hn,
      ← ENNReal.ofReal_mul (one_div_pos.mpr hpos).le]
    congr 1
    unfold rho
    field_simp [hpos.ne',gamma_pos.ne']

end Tridisk
