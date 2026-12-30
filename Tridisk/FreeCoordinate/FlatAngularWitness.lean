import Tridisk.FreeCoordinate.FlatPatchCayley
import Tridisk.ContactGeometry.AngularNormSquare
import Tridisk.ContactGeometry.TorusNullDirection

/-! The printed rational null direction is also null for the actual angular
Hessian of the normalized polynomial, not just for a surrogate matrix. -/

namespace Tridisk.FreeCoordinate

open Complex MvPolynomial ContactGeometry
open scoped ComplexConjugate

noncomputable def flatNullDirection (i : Fin 3) : ℝ := nullTransverse flatParameter i

noncomputable def flatNormalizingFactor : ℝ := 978 + (flatParameter : ℝ)

noncomputable def flatNormalizedPolynomial : Polynomial 3 :=
  C ((1 / flatNormalizingFactor : ℝ) : ℂ) *
    (C 167 + C 407 * (X 0 + X 1) + C 111 * (X 0 ^ 2 + X 1 ^ 2) +
      C (flatParameter : ℂ) * X 2 ^ 2 - C 225 * (X 0 * X 1) -
      C 180 * (X 0 * X 2) + C 180 * (X 1 * X 2))

theorem flatNormalizingFactor_pos : 0 < flatNormalizingFactor := by
  norm_num [flatNormalizingFactor,flatParameter]

theorem flatNormalized_eval (z : Fin 3 → ℂ) :
    eval z flatNormalizedPolynomial =
      flatSignedValue (z 0) (z 1) (z 2) / (flatNormalizingFactor : ℂ) := by
  simp [flatNormalizedPolynomial,flatSignedValue,one_div,div_eq_mul_inv]; ring

noncomputable def flatAngularCoefficient : Fin 9 → ℂ := fun i =>
  (![167,407,407,111,111,(flatParameter : ℂ),-225,-180,180] : Fin 9 → ℂ) i /
    (flatNormalizingFactor : ℂ)

noncomputable def flatAngularFrequency (v : Fin 3 → ℝ) : Fin 9 → ℝ :=
  ![0,v 0,v 1,2*v 0,2*v 1,2*v 2,v 0+v 1,v 0+v 2,v 1+v 2]

private noncomputable def flatAngle (t u : ℝ) : ℂ :=
  exp (((u:ℂ)*I)*(t:ℂ))

private theorem flatAngle_add (t u v : ℝ) : flatAngle t (u+v) = flatAngle t u * flatAngle t v := by
  unfold flatAngle
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem flatAngle_double (t u : ℝ) : flatAngle t (2*u) = flatAngle t u ^ 2 := by
  rw [two_mul,flatAngle_add,pow_two]

private theorem flatNormalized_line (v : Fin 3 → ℝ) (t : ℝ) :
    eval (fun i => exp (((t*v i : ℝ):ℂ)*I)) flatNormalizedPolynomial =
      ∑ j : Fin 9, flatAngularCoefficient j * exp (((flatAngularFrequency v j : ℝ):ℂ)*I*(t:ℂ)) := by
  rw [flatNormalized_eval]
  have ha (u : ℝ) : exp (((t*u : ℝ):ℂ)*I) = flatAngle t u := by
    unfold flatAngle
    congr 1
    push_cast
    ring
  simp_rw [ha]
  change flatSignedValue (flatAngle t (v 0)) (flatAngle t (v 1)) (flatAngle t (v 2)) /
    (flatNormalizingFactor : ℂ) =
      ∑ j, flatAngularCoefficient j * flatAngle t (flatAngularFrequency v j)
  simp [flatAngularCoefficient,flatAngularFrequency,flatSignedValue,Fin.sum_univ_succ,
    flatAngle_add,flatAngle_double,show flatAngle t 0 = 1 by simp [flatAngle]]
  ring

theorem flatNormalized_at_ones : eval (fun _ => (1 : ℂ)) flatNormalizedPolynomial = 1 := by
  rw [flatNormalized_eval]
  have h : flatSignedValue 1 1 1 = (flatNormalizingFactor : ℂ) := by
    simp [flatSignedValue,flatNormalizingFactor]; ring
  rw [h, div_self]
  exact_mod_cast flatNormalizingFactor_pos.ne'

private theorem flatNull_squareJet_zero :
    angularNormSquareJet flatAngularCoefficient (flatAngularFrequency flatNullDirection) 2 0 = 0 := by
  rw [angularNormSquareJet_two]
  have h0 : nullTransverse flatParameter 0 = (15215940/25269523 : ℚ) := by decide +kernel
  have h1 : nullTransverse flatParameter 1 = (3381660/25269523 : ℚ) := by decide +kernel
  have h2 : nullTransverse flatParameter 2 = 1 := rfl
  simp only [complexAngularMoment,flatAngularCoefficient,flatAngularFrequency,flatNullDirection,
    Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,h0,h1,h2]
  -- Move real factors out of the complex second moment before exact reduction.
  norm_num [flatNormalizingFactor,flatParameter,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem flatNormalized_hessian_null :
    torusContactHessian flatNormalizedPolynomial (fun _ => 1) flatNullDirection flatNullDirection = 0 := by
  have hline := (torusContact_lineDerivatives flatNormalizedPolynomial (fun _ => 1) flatNullDirection).1
  simp only [one_mul] at hline
  rw [← hline]
  have he : (fun t : ℝ => ‖eval (fun i => exp (((t*flatNullDirection i : ℝ):ℂ)*I))
      flatNormalizedPolynomial‖^2) =
      angularNormSquareJet flatAngularCoefficient (flatAngularFrequency flatNullDirection) 0 := by
    funext t
    rw [flatNormalized_line,angularNormSquareJet_zero]
  rw [he]
  have hd (m : ℕ) :
      iteratedDeriv m (angularNormSquareJet flatAngularCoefficient
        (flatAngularFrequency flatNullDirection) 0) =
      angularNormSquareJet flatAngularCoefficient (flatAngularFrequency flatNullDirection) m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [iteratedDeriv_succ,hm]
      funext t
      exact (hasDerivAt_angularNormSquareJet _ _ m t).deriv
  rw [hd]
  exact flatNull_squareJet_zero

end Tridisk.FreeCoordinate
