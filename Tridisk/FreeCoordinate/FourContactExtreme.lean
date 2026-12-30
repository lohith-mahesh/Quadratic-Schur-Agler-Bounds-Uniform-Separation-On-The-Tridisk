import Tridisk.FreeCoordinate.FourContactGeometry
import Tridisk.FreeCoordinate.FourContactStationarity
import Tridisk.FreeCoordinate.ContactJetExtreme

/-! Injective value/tangent tests force the rational four-contact
quadratic to be extreme as soon as the global scalar bound is available. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ComplexConjugate BigOperators

abbrev Coefficients := Fin 20 → ℝ

private theorem coefficient_add (a b : Coefficients) (m : Fin 10) :
    complexCoefficient (a + b) m = complexCoefficient a m + complexCoefficient b m := rfl

private theorem coefficient_smul (r : ℝ) (a : Coefficients) (m : Fin 10) :
    complexCoefficient (r • a) m = (r : ℂ) * complexCoefficient a m := by
  apply Complex.ext <;> simp [complexCoefficient, Pi.smul_apply, mul_re, mul_im]

noncomputable def evaluationLinear (p : Fin 3 → ℂ) : Coefficients →ₗ[ℝ] ℂ where
  toFun c := evalQuadratic c p
  map_add' a b := by simp [evalQuadratic, coefficient_add, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' r a := by
    simp [evalQuadratic, coefficient_smul, Complex.real_smul, Finset.mul_sum, mul_assoc]

noncomputable def angularLinear (s : Fin 4) (d : Fin 3) : Coefficients →ₗ[ℝ] ℝ where
  toFun c := angularJet c s d
  map_add' a b := by
    simp [angularJet, evalMonomialVariation, coefficient_add, mul_add, add_mul,
      Finset.sum_add_distrib] <;> ring
  map_smul' r a := by
    unfold angularJet evalMonomialVariation
    have he (m : Fin 10) : (exponent m d : ℂ) * complexCoefficient (r • a) m *
        pointMonomial (pointValue s) m = (r : ℂ) *
      ((exponent m d : ℂ) * complexCoefficient a m * pointMonomial (pointValue s) m) := by
      rw [coefficient_smul]
      ring
    simp only [he, ← Finset.mul_sum]
    rw [← mul_left_comm]
    simp [mul_im] <;> ring

def scalarUnitBall : Set Coefficients :=
  {c | ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) → ‖evalQuadratic c p‖ ≤ 1}

theorem exact_extreme_of_global_bound
    (h : exactCoefficient ∈ scalarUnitBall) :
    exactCoefficient ∈ scalarUnitBall.extremePoints ℝ := by
  apply extreme_of_injective_contacts scalarUnitBall exactCoefficient h
    (fun s => evaluationLinear (pointValue s)) angularLinear
  · intro c hc s
    exact hc _ (pointValue_norm s)
  · intro s
    change ‖evalQuadratic exactCoefficient (pointValue s)‖ = 1
    rw [exact_value_at_contact, phaseValue_norm]
  · intro c hc s he d
    change evalQuadratic c (pointValue s) = evalQuadratic exactCoefficient (pointValue s) at he
    rw [exact_value_at_contact] at he
    exact unit_contact_stationary c s hc he d
  · exact jets_injective

end Tridisk.FreeCoordinate.FourContact
