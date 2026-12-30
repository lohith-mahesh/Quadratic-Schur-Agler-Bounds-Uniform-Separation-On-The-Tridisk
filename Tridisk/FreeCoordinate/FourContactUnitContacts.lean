import Tridisk.FreeCoordinate.FourContactValueRows
import Tridisk.FreeCoordinate.FourContactJetReplay

/-! The exact rational quadratic meets the unit circle at four distinct
torus vectors. This uses the checked real and imaginary value equations
independently of the tangent tests. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

set_option maxRecDepth 5000

noncomputable def exactCoefficient (j : Fin 20) : ℝ :=
  (scaledCoefficient j : ℝ) / (coefficientDenominator : ℝ)

theorem coefficientDenominator_pos : 0 < coefficientDenominator := by
  decide +kernel

def ExactJetEquations : Prop := ∀ i : Fin 20,
  ∑ j, exactJetEntry i j * scaledCoefficient j = coefficientDenominator * exactJetTarget i

theorem normalizedJetEquation_of_jet (hJet : ExactJetEquations) (i : Fin 20) :
    rowApplication exactCoefficient i = (exactJetTarget i : ℝ) := by
  unfold rowApplication exactCoefficient
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  have hD : (coefficientDenominator : ℝ) ≠ 0 := by
    exact_mod_cast coefficientDenominator_pos.ne'
  apply (div_eq_iff hD).2
  rw [mul_comm (exactJetTarget i : ℝ) (coefficientDenominator : ℝ)]
  exact_mod_cast hJet i

theorem exact_value_at_contact_of_jet (hJet : ExactJetEquations) (s : Fin 4) :
    evalQuadratic exactCoefficient (pointValue s) = phaseValue s := by
  have hR := normalizedJetEquation_of_jet hJet (rowIndex s 0)
  have hI := normalizedJetEquation_of_jet hJet (rowIndex s 1)
  rw [value_row_re, rawValue_eval] at hR
  rw [value_row_im, rawValue_eval] at hI
  simp only [exactJetTarget, contact_rowIndex, kind_rowIndex, Fin.val_zero, Fin.val_one,
    Int.cast_mul, mul_re, mul_im, intCast_re, intCast_im, zero_mul, mul_zero, sub_zero,
    add_zero, zero_add] at hR hI
  have hcomplex : (phaseDenominator s : ℂ) * (monomialDenominator s : ℂ) *
      evalQuadratic exactCoefficient (pointValue s) =
      (monomialDenominator s : ℂ) * complexPair (phaseNumerator s) := by
    apply Complex.ext
    · simpa only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, mul_zero, sub_zero, zero_add, add_zero, complexPair, mul_assoc] using hR
    · simpa only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, mul_zero, sub_zero, zero_add, add_zero, complexPair, mul_assoc] using hI
  have hM : (monomialDenominator s : ℂ) ≠ 0 := by exact_mod_cast (monomialDenominator_pos s).ne'
  have hP : (phaseDenominator s : ℂ) ≠ 0 := by exact_mod_cast (phaseDenominator_pos s).ne'
  apply (eq_div_iff hP).2
  apply mul_left_cancel₀ hM
  simpa [mul_comm, mul_left_comm, mul_assoc] using hcomplex

theorem phaseParameter_injective : Function.Injective phaseParameter := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [phaseParameter] at h ⊢

theorem phase_parameter_recovery (s : Fin 4) :
    (phaseValue s).im / (1 + (phaseValue s).re) * (cayleyScale : ℝ) =
      (phaseParameter s : ℝ) := by
  let x : ℝ := (phaseParameter s : ℝ)
  let W : ℝ := (cayleyScale : ℝ)
  have hW : W ≠ 0 := by norm_num [W, cayleyScale]
  have hD : W ^ 2 + x ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hW) (sq_nonneg x)).ne'
  have hr : (phaseValue s).re = (W ^ 2 - x ^ 2) / (W ^ 2 + x ^ 2) := by
    rw [phaseValue, cayleyValue, ← Complex.ofReal_intCast, Complex.div_ofReal_re]
    simp [cayleyNumerator, cayleyDenominator, rotation, gmul, complexPair, W, x]
  have hi : (phaseValue s).im = (2 * W * x) / (W ^ 2 + x ^ 2) := by
    rw [phaseValue, cayleyValue, ← Complex.ofReal_intCast, Complex.div_ofReal_im]
    simp [cayleyNumerator, cayleyDenominator, rotation, gmul, complexPair, W, x]
  have hsum : 1 + (W ^ 2 - x ^ 2) / (W ^ 2 + x ^ 2) =
      (2 * W ^ 2) / (W ^ 2 + x ^ 2) := by field_simp [hD]; ring
  rw [hi, hr, hsum, div_div_div_cancel_right₀ hD]
  change (2 * W * x) / (2 * W ^ 2) * W = x
  field_simp [hW]
  ring

theorem phaseValue_injective : Function.Injective phaseValue := by
  intro a b h
  apply phaseParameter_injective
  have he : (phaseValue a).im / (1 + (phaseValue a).re) * (cayleyScale : ℝ) =
      (phaseValue b).im / (1 + (phaseValue b).re) * (cayleyScale : ℝ) :=
    congrArg (fun z : ℂ => z.im / (1 + z.re) * (cayleyScale : ℝ)) h
  rw [phase_parameter_recovery, phase_parameter_recovery] at he
  exact_mod_cast he

theorem exact_unit_contacts_distinct_of_jet (hJet : ExactJetEquations) :
    Function.Injective pointValue ∧
      ∀ s, ‖evalQuadratic exactCoefficient (pointValue s)‖ = 1 := by
  refine ⟨?_, fun s => by rw [exact_value_at_contact_of_jet hJet, phaseValue_norm]⟩
  intro s t h
  apply phaseValue_injective
  have he := congrArg (evalQuadratic exactCoefficient) h
  simpa only [exact_value_at_contact_of_jet hJet] using he

theorem exact_value_at_contact (s : Fin 4) :
    evalQuadratic exactCoefficient (pointValue s) = phaseValue s :=
  exact_value_at_contact_of_jet exactJetEquation s

theorem exact_unit_contacts_distinct :
    Function.Injective pointValue ∧ ∀ s, ‖evalQuadratic exactCoefficient (pointValue s)‖ = 1 :=
  exact_unit_contacts_distinct_of_jet exactJetEquation

end Tridisk.FreeCoordinate.FourContact
