import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-variable slice facts for a whole norming coordinate circle.
A degree-two slice of constant unit modulus has only one nonzero
coefficient; a unit quadratic leading coefficient is already saturated. -/

namespace Tridisk.ContactGeometry

open Polynomial
open scoped ComplexConjugate
open Complex in
private theorem unitCircle_infinite : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let g (t : ℝ) : ℂ := exp (t * I)
  have hinj : Set.InjOn g (Set.Icc 0 Real.pi) := by
    intro x hx y hy hxy
    apply Real.strictAntiOn_cos.injOn hx hy
    simpa only [g, exp_ofReal_mul_I_re] using congrArg Complex.re hxy
  refine ((Set.Icc_infinite Real.pi_pos).image hinj).mono ?_
  rintro _ ⟨t, _, rfl⟩
  exact norm_exp_ofReal_mul_I t

private noncomputable def circleSlice (a b c : ℂ) : ℂ[X] :=
  monomial 0 a + monomial 1 b + monomial 2 c

private theorem circleSlice_eval (a b c z : ℂ) :
    (circleSlice a b c).eval z = a + b*z + c*z^2 := by
  simp [circleSlice, eval_monomial]

open Complex in
/-- A normalized quadratic slice that is unimodular on the whole circle
has exactly one nonzero coefficient. -/
theorem normingCircle_coefficients (a b c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a+b*z+c*z^2‖ = 1) :
    (‖a‖ = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ ‖b‖ = 1 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ ‖c‖ = 1) := by
  let P := circleSlice a b c
  let Q := circleSlice (conj c) (conj b) (conj a)
  have hid : P*Q = (X : ℂ[X])^2 := by
    apply eq_of_infinite_eval_eq
    refine unitCircle_infinite.mono ?_
    intro z hz
    have hz' : ‖z‖ = 1 := hz
    have hnorm : normSq z = 1 := by rw [← Complex.sq_norm, hz', one_pow]
    have hzz : z * conj z = 1 := by rw [Complex.mul_conj, hnorm, ofReal_one]
    have hh : normSq (a+b*z+c*z^2) = 1 := by rw [← Complex.sq_norm, h z hz', one_pow]
    have hq : conj (a+b*z+c*z^2) * z^2 = conj c + conj b * z + conj a * z^2 := by
      simp only [map_add, map_mul, map_pow]
      calc
        (conj a + conj b * conj z + conj c * conj z ^ 2) * z ^ 2 =
            conj a * z^2 + conj b * z * (z * conj z) +
              conj c * (z * conj z)^2 := by ring
        _ = _ := by rw [hzz]; ring
    change (P*Q).eval z = ((X : ℂ[X])^2).eval z
    rw [eval_mul, show P.eval z = _ from circleSlice_eval a b c z,
      show Q.eval z = _ from circleSlice_eval _ _ _ z, eval_pow, eval_X, ← hq,
      ← mul_assoc, Complex.mul_conj, hh, ofReal_one, one_mul]
  have h₄ : c * conj a = 0 := by
    have hc := congrArg (fun p : ℂ[X] => p.coeff 4) hid
    change (P*Q).coeff 4 = ((X : ℂ[X])^2).coeff 4 at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simpa [P, Q, circleSlice, Finset.sum_range_succ, coeff_monomial, coeff_X_pow] using hc
  have h₃ : b * conj a + c * conj b = 0 := by
    have hc := congrArg (fun p : ℂ[X] => p.coeff 3) hid
    change (P*Q).coeff 3 = ((X : ℂ[X])^2).coeff 3 at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simpa [P, Q, circleSlice, Finset.sum_range_succ, coeff_monomial, coeff_X_pow] using hc
  have h_one := h 1 norm_one
  by_cases ha : a = 0
  · simp only [ha, map_zero, mul_zero, zero_add] at h₃
    rcases mul_eq_zero.mp h₃ with hc | hb
    · exact Or.inr (Or.inl ⟨ha, by simpa [ha, hc] using h_one, hc⟩)
    · have hb' : b = 0 := by simpa using congrArg (starRingEnd ℂ) hb
      exact Or.inr (Or.inr ⟨ha, hb', by simpa [ha, hb'] using h_one⟩)
  · have hca : conj a ≠ 0 := fun hz => ha (by simpa using congrArg (starRingEnd ℂ) hz)
    have hc : c = 0 := (mul_eq_zero.mp h₄).resolve_right hca
    simp only [hc, zero_mul, add_zero] at h₃
    have hb : b = 0 := (mul_eq_zero.mp h₃).resolve_right hca
    exact Or.inl ⟨by simpa [hb, hc] using h_one, hb, hc⟩

open Complex in
/-- A quadratic slice of norm at most one whose quadratic coefficient
has modulus one is the leading monomial. Four orthogonal probes suffice. -/
theorem diskSlice_saturated_leadingCoefficient (a b c : ℂ) (hc : ‖c‖ = 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a+b*z+c*z^2‖ ≤ 1) : a = 0 ∧ b = 0 := by
  have ht (z : ℂ) (hz : ‖z‖ = 1) : normSq (a+b*z+c*z^2) ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [h z hz, norm_nonneg (a+b*z+c*z^2)]
  have h1 : normSq (a+b+c) ≤ 1 := by simpa using ht 1 norm_one
  have h2 : normSq (a-b+c) ≤ 1 := by
    simpa [sub_eq_add_neg] using ht (-1) (by simp)
  have h3 : normSq (a+b*I-c) ≤ 1 := by
    simpa [I_sq, sub_eq_add_neg] using ht I (by simp)
  have h4 : normSq (a-b*I-c) ≤ 1 := by
    simpa [neg_sq, I_sq, sub_eq_add_neg] using ht (-I) (by simp)
  have he : normSq (a+b+c)+normSq (a-b+c)+normSq (a+b*I-c)+normSq (a-b*I-c) =
      4*(normSq a + normSq b + normSq c) := by
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    ring
  have hC : normSq c = 1 := by rw [← Complex.sq_norm, hc, one_pow]
  have hA : normSq a = 0 := by linarith [normSq_nonneg a, normSq_nonneg b]
  have hB : normSq b = 0 := by linarith [normSq_nonneg b]
  exact ⟨normSq_eq_zero.mp hA, normSq_eq_zero.mp hB⟩

end Tridisk.ContactGeometry

