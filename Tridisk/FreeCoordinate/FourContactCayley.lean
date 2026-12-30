import Tridisk.FreeCoordinate.FourContactJetData
import Mathlib.Data.Complex.Norm

/-! Interpret the integer contact and phase data as unit complex numbers.
Every monomial is evaluated using a single common denominator per contact. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

noncomputable def complexPair (z : Pair ℤ) : ℂ := ⟨z.1, z.2⟩

@[simp] theorem complexPair_mul (a b : Pair ℤ) :
    complexPair (gmul a b) = complexPair a * complexPair b := by
  apply Complex.ext <;> simp [complexPair, gmul, mul_re, mul_im]

@[simp] theorem complexPair_pow (a : Pair ℤ) (n : ℕ) :
    complexPair (gpow a n) = complexPair a ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [gpow, complexPair]
  | succ n ih => rw [gpow, complexPair_mul, ih, pow_succ]

@[simp] theorem complexPair_conj (a : Pair ℤ) :
    complexPair (gconj a) = conj (complexPair a) := by
  apply Complex.ext <;> simp [complexPair, gconj]

@[simp] theorem complexPair_real (a : ℤ) : complexPair (a, 0) = (a : ℂ) := by
  apply Complex.ext <;> simp [complexPair]

theorem cayleyDenominator_pos (t : ℤ) : 0 < cayleyDenominator t := by
  unfold cayleyDenominator cayleyScale
  positivity

noncomputable def cayleyValue (t : ℤ) (r : Fin 4) : ℂ :=
  complexPair (cayleyNumerator t r) / (cayleyDenominator t : ℂ)

theorem cayleyValue_norm (t : ℤ) (r : Fin 4) : ‖cayleyValue t r‖ = 1 := by
  have hrot : normSq (complexPair (rotation r)) = 1 := by
    fin_cases r <;> norm_num [complexPair, rotation, normSq_apply]
  have hp : (cayleyDenominator t : ℝ) ≠ 0 := by
    exact_mod_cast (cayleyDenominator_pos t).ne'
  rw [cayleyValue, norm_def, normSq_div, cayleyNumerator, complexPair_mul, normSq_mul,
    hrot, one_mul, normSq_intCast]
  have hs : normSq (complexPair (cayleyScale ^ 2 - t ^ 2, 2 * cayleyScale * t)) =
      (cayleyDenominator t : ℝ) * (cayleyDenominator t : ℝ) := by
    simp only [complexPair, normSq_apply, cayleyDenominator]
    push_cast
    ring
  rw [hs, div_self (mul_ne_zero hp hp), Real.sqrt_one]

noncomputable def pointValue (s : Fin 4) (d : Fin 3) : ℂ :=
  cayleyValue (pointParameters s d) (pointRotation s d)

noncomputable def phaseValue (s : Fin 4) : ℂ := cayleyValue (phaseParameter s) 0

theorem pointValue_norm (s : Fin 4) (d : Fin 3) : ‖pointValue s d‖ = 1 :=
  cayleyValue_norm .. 

theorem phaseValue_norm (s : Fin 4) : ‖phaseValue s‖ = 1 :=
  cayleyValue_norm ..

theorem pointDenominator_pos (s : Fin 4) (d : Fin 3) : 0 < pointDenominator s d :=
  cayleyDenominator_pos ..

theorem monomialDenominator_pos (s : Fin 4) : 0 < monomialDenominator s := by
  unfold monomialDenominator
  exact pow_pos (mul_pos (mul_pos (pointDenominator_pos s 0)
    (pointDenominator_pos s 1)) (pointDenominator_pos s 2)) _

theorem phaseDenominator_pos (s : Fin 4) : 0 < phaseDenominator s := cayleyDenominator_pos ..

noncomputable def pointMonomial (p : Fin 3 → ℂ) (j : Fin 10) : ℂ :=
  p 0 ^ exponent j 0 * p 1 ^ exponent j 1 * p 2 ^ exponent j 2

theorem monomialNumerator_value (s : Fin 4) (j : Fin 10) :
    complexPair (monomialNumerator s j) =
      (monomialDenominator s : ℂ) * pointMonomial (pointValue s) j := by
  have hf (d : Fin 3) :
      complexPair (gmul (gpow (pointNumerator s d) (exponent j d))
        (pointDenominator s d ^ (2 - exponent j d), 0)) =
        (pointDenominator s d : ℂ) ^ 2 * pointValue s d ^ exponent j d := by
    have hle : exponent j d ≤ 2 := by fin_cases j <;> fin_cases d <;> decide
    have hsum : exponent j d + (2 - exponent j d) = 2 := by omega
    have hD : (pointDenominator s d : ℂ) ≠ 0 := by
      exact_mod_cast (pointDenominator_pos s d).ne'
    have hp : (pointDenominator s d : ℂ) * pointValue s d =
        complexPair (pointNumerator s d) := mul_div_cancel₀ _ hD
    rw [complexPair_mul, complexPair_pow, complexPair_real, Int.cast_pow, ← hp, mul_pow,
      mul_right_comm, ← pow_add, hsum]
  unfold monomialNumerator
  rw [complexPair_mul, complexPair_mul, hf, hf, hf]
  simp only [monomialDenominator, pointMonomial, Int.cast_pow, Int.cast_mul]
  ring

end Tridisk.FreeCoordinate.FourContact
