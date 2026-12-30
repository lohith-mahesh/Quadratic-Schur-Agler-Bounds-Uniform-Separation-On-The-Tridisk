import Tridisk.FreeCoordinate.FourContactExteriorBound
import Tridisk.FreeCoordinate.FourContactExtreme
import Tridisk.FreeCoordinate.FourContactLocalStrictness

/-! The final passage from verified exterior and local bounds to four
distinct scalar maxima and scalar extremality. -/

namespace Tridisk.FreeCoordinate.FourContact

open Certificates.BernsteinCube

theorem exact_four_maxima_of_certificates
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (hlocal : ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) → InBaseContactOrbit (p 0) (p 1) (p 2) →
      (∀ s, p ≠ pointValue s) → ‖evalQuadratic exactCoefficient p‖ < 1) :
    exactCoefficient ∈ scalarUnitBall.extremePoints ℝ ∧ Function.Injective pointValue ∧
      ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) →
        (‖evalQuadratic exactCoefficient p‖ = 1 ↔ ∃ s, p = pointValue s) := by
  have hsmall (p : Fin 3 → ℂ) (hp : ∀ j, ‖p j‖ = 1) (hne : ∀ s, p ≠ pointValue s) :
      ‖evalQuadratic exactCoefficient p‖ < 1 := by
    by_cases hh : InBaseContactOrbit (p 0) (p 1) (p 2)
    · exact hlocal p hp hh hne
    · exact exact_exterior_bound_of_base_certificate hc p hp hh
  have hb : exactCoefficient ∈ scalarUnitBall := by
    intro p hp
    by_cases hs : ∃ s, p = pointValue s
    · obtain ⟨s, rfl⟩ := hs
      exact (exact_unit_contacts_distinct.2 s).le
    · exact (hsmall p hp (fun s h => hs ⟨s,h⟩)).le
  refine ⟨exact_extreme_of_global_bound hb, exact_unit_contacts_distinct.1, fun p hp => ⟨?_, ?_⟩⟩
  · intro he
    by_contra h
    exact (hsmall p hp (fun s heq => h ⟨s,heq⟩)).ne he
  · rintro ⟨s, rfl⟩
    exact exact_unit_contacts_distinct.2 s

theorem exact_four_maxima_of_B1
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0))) :
    exactCoefficient ∈ scalarUnitBall.extremePoints ℝ ∧ Function.Injective pointValue ∧
      (∀ k v, v ≠ 0 → angularSecond exactCoefficient (pointValue k) v < 0) ∧
      ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) →
        (‖evalQuadratic exactCoefficient p‖ = 1 ↔ ∃ s, p = pointValue s) := by
  have ⟨hext, hinj, hcontact⟩ := exact_four_maxima_of_certificates hc
    (fun p _ hp hne => exact_local_strictness_on_orbit p hp hne)
  exact ⟨hext, hinj, exact_contacts_angular_nondegenerate, hcontact⟩

end Tridisk.FreeCoordinate.FourContact
