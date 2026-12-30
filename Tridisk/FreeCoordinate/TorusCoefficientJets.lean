import Tridisk.FreeCoordinate.TorusCoefficientBall
import Tridisk.FreeCoordinate.FlatContactFace
import Tridisk.ContactGeometry.TorusNullDirection

/-! On any finite monomial family, complex value, tangent and acceleration
are continuous linear coefficient functionals. The scalar bound supplies
the sign of the squared-modulus Hessian at a normalized contact. -/

namespace Tridisk.FreeCoordinate

open Complex ContactGeometry
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable (m : ι → Fin d →₀ ℕ) (z : Fin d → ℂ) (v : Fin d → ℝ)

noncomputable def coefficientMoment (k : ℕ) : (ι → ℂ) →L[ℝ] ℂ :=
  coefficientFunctional (fun i ↦ monomialCharacter z (m i) *
    ((angularWeight (m i) v : ℂ) * I) ^ k)

theorem coefficientMoment_zero (c : ι → ℂ) :
    coefficientMoment m z v 0 c = MvPolynomial.eval z (coefficientPolynomial m c) := by
  simp [coefficientMoment, eval_coefficientPolynomial]

private theorem coefficientMoment_identify (c : ι → ℂ) (k : ℕ) :
    coefficientMoment m z v k c = complexAngularMoment
      (fun i ↦ c i * monomialCharacter z (m i)) (fun i ↦ angularWeight (m i) v) k := by
  simp only [coefficientMoment, coefficientFunctional_apply, complexAngularMoment]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem monomialCharacter_angular (e : Fin d →₀ ℕ) (t : ℝ) :
    monomialCharacter (fun j ↦ z j * exp (((t * v j : ℝ) : ℂ) * I)) e =
      monomialCharacter z e * exp (((angularWeight e v : ℂ) * I) * (t : ℂ)) := by
  simp only [monomialCharacter, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]
  congr 1
  simp only [angularWeight]
  push_cast
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def coefficientSquareJet (c : ι → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  angularNormSquareJet (fun i ↦ c i * monomialCharacter z (m i))
    (fun i ↦ angularWeight (m i) v) n t

private theorem coefficientSquareJet_zero (c : ι → ℂ) (t : ℝ) :
    coefficientSquareJet m z v c 0 t =
      ‖MvPolynomial.eval (fun j ↦ z j * exp (((t * v j : ℝ) : ℂ) * I))
        (coefficientPolynomial m c)‖ ^ 2 := by
  rw [coefficientSquareJet, angularNormSquareJet_zero, eval_coefficientPolynomial]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [monomialCharacter_angular, mul_assoc]

private theorem coefficientSquareJet_two (c : ι → ℂ) :
    coefficientSquareJet m z v c 2 0 =
      modulusSecond (coefficientMoment m z v 0 c)
        (coefficientMoment m z v 1 c) (coefficientMoment m z v 2 c) := by
  rw [coefficientSquareJet, angularNormSquareJet_two]
  have hc₂ : (2 : ℂ).re = 2 := rfl
  have hi₂ : (2 : ℂ).im = 0 := rfl
  simp only [coefficientMoment_identify, modulusSecond, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply, hc₂, hi₂, zero_mul, sub_zero]
  ring

private theorem coefficientSquareJet_hasDerivAt (c : ι → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (coefficientSquareJet m z v c n) (coefficientSquareJet m z v c (n + 1) t) t :=
  hasDerivAt_angularNormSquareJet (fun i ↦ c i * monomialCharacter z (m i))
    (fun i ↦ angularWeight (m i) v) n t

/-- The affine coefficient moments recover the actual angular Hessian
diagonal of the squared modulus. -/
theorem coefficientMoment_hessian (c : ι → ℂ) :
    torusContactHessian (coefficientPolynomial m c) z v v =
      modulusSecond (coefficientMoment m z v 0 c)
        (coefficientMoment m z v 1 c) (coefficientMoment m z v 2 c) := by
  have hj := (torusContact_lineDerivatives (coefficientPolynomial m c) z v).1
  simp_rw [← coefficientSquareJet_zero m z v c] at hj
  have hd (n : ℕ) : iteratedDeriv n (coefficientSquareJet m z v c 0) =
      coefficientSquareJet m z v c n := by
    induction n with
    | zero => simp
    | succ n hn =>
        rw [iteratedDeriv_succ, hn]
        funext t
        exact (coefficientSquareJet_hasDerivAt m z v c n t).deriv
  exact (hj.symm.trans (congrFun (hd 2) 0)).trans (coefficientSquareJet_two m z v c)

/-- At a contact on the scalar unit ball the linear phase jets have zero real
part after rotating the contact value to one, and the second variation is
nonpositive. -/
theorem coefficientMoment_contact (zT : Torus d) {c : ι → ℂ}
    (hc : c ∈ torusCoefficientBall m)
    (hvalue : ‖coefficientMoment m zT.val v 0 c‖ = 1) :
    (conj (coefficientMoment m zT.val v 0 c) * coefficientMoment m zT.val v 1 c).re = 0 ∧
      modulusSecond (coefficientMoment m zT.val v 0 c)
        (coefficientMoment m zT.val v 1 c) (coefficientMoment m zT.val v 2 c) ≤ 0 := by
  let g := coefficientSquareJet m zT.val v c
  have hmax (t : ℝ) : g 0 t ≤ g 0 0 := by
    let w : Torus d := ⟨fun j ↦ zT.val j * exp (((t * v j : ℝ) : ℂ) * I), fun j ↦ by
      rw [norm_mul, zT.property j, norm_exp_ofReal_mul_I, one_mul]⟩
    have h := hc w
    have hAt0 : g 0 0 = 1 := by
      rw [show g 0 0 = _ from coefficientSquareJet_zero m zT.val v c 0]
      simp only [zero_mul, ofReal_zero, exp_zero, mul_one, ← coefficientMoment_zero m zT.val v,
        hvalue, one_pow]
    rw [hAt0, show g 0 t = ‖MvPolynomial.eval w.val (coefficientPolynomial m c)‖ ^ 2
      from coefficientSquareJet_zero m zT.val v c t]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (g n) (g (n + 1) t) t :=
    coefficientSquareJet_hasDerivAt m zT.val v c n t
  have hfirst : g 1 0 = 0 :=
    (show IsLocalMax (g 0) 0 from Filter.Eventually.of_forall hmax).hasDerivAt_eq_zero (hd _ _)
  have hsecond := topDerivative_nonpos_at_maximum g 2 (by decide) hd hmax (by
    intro k hk hk'
    have hh : k = 1 := by omega
    rw [hh]; exact hfirst)
  refine ⟨?_, (coefficientSquareJet_two m zT.val v c).symm.le.trans hsecond⟩
  let V := coefficientMoment m zT.val v 0 c
  let b (i : ι) := conj V * (c i * monomialCharacter zT.val (m i))
  let freq (i : ι) := angularWeight (m i) v
  let r := harmonicDerivative b freq
  have r0 (t : ℝ) : r 0 t =
      (conj V * MvPolynomial.eval (fun j ↦ zT.val j * exp (((t * v j : ℝ) : ℂ) * I))
        (coefficientPolynomial m c)).re := by
    rw [eval_coefficientPolynomial, Finset.mul_sum, Complex.re_sum]
    simp only [r, harmonicDerivative, b, freq, pow_zero, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [monomialCharacter_angular]
    simp only [mul_assoc]
  have r1 : r 1 0 = (conj V * coefficientMoment m zT.val v 1 c).re := by
    simp only [r, harmonicDerivative, b, freq, coefficientMoment, coefficientFunctional_apply,
      Finset.mul_sum, Complex.re_sum, pow_one, ofReal_zero, mul_zero, exp_zero, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  have hr0 : r 0 0 = 1 := by
    rw [r0]
    simp only [zero_mul, ofReal_zero, exp_zero, mul_one, ← coefficientMoment_zero m zT.val v]
    change (conj V * V).re = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, ← Complex.sq_norm, hvalue, one_pow]
  have hrmax (t : ℝ) : r 0 t ≤ r 0 0 := by
    rw [r0, hr0]
    let w : Torus d := ⟨fun j ↦ zT.val j * exp (((t * v j : ℝ) : ℂ) * I), fun j ↦ by
      rw [norm_mul, zT.property j, norm_exp_ofReal_mul_I, one_mul]⟩
    calc
      _ ≤ ‖conj V * MvPolynomial.eval w.val (coefficientPolynomial m c)‖ := Complex.re_le_norm _
      _ = ‖MvPolynomial.eval w.val (coefficientPolynomial m c)‖ := by
        rw [norm_mul, norm_conj, hvalue, one_mul]
      _ ≤ 1 := hc w
  have hrstat : r 1 0 = 0 :=
    (show IsLocalMax (r 0) 0 from Filter.Eventually.of_forall hrmax).hasDerivAt_eq_zero
      (hasDerivAt_harmonicDerivative b freq 0 0)
  exact r1.symm.trans hrstat

end Tridisk.FreeCoordinate
