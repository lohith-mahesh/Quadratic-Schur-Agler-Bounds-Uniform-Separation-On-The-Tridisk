import Tridisk.FreeCoordinate.ContactMaximum
import Tridisk.FreeCoordinate.CanonicalPeakUniqueness

/-! Once the exterior certificates are supplied, the exact four maxima
are determined by uniqueness in the canonical rectangle. -/

namespace Tridisk.FreeCoordinate

open Certificates.BernsteinCube
open scoped ComplexConjugate

private theorem pinnedMaximum_height_bound {u : Fin 3 → ℝ}
    (h : IsPinnedMaximum (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2)))
    (w : Fin 3 → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    Complex.normSq (peakDatumValue w) ≤
      Complex.normSq (peakDatumValue (fun i => chart (peakRotation 2 i) (u i))) := by
  have h0 : peakRotation 2 0 = 2 := rfl
  have h1 : peakRotation 2 1 = 2 := rfl
  have h2 : peakRotation 2 2 = 0 := rfl
  rw [← Complex.sq_norm,← Complex.sq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  simp only [peakDatumValue,h0,h1,h2,norm_div]
  have hn : 0 ≤ ‖(1000 : ℂ)‖ := norm_nonneg _
  exact div_le_div_of_nonneg_right (h.2.2.2 _ _ _ (hw 0) (hw 1) (hw 2)) hn

private theorem canonicalMaximum_encloses {u : Fin 3 → ℝ}
    (h : (fourContactRectangle 2 2 0).contains u) (i : Fin 3) :
    (peakEndpoints 2 i).Encloses peakScale (u i) := by
  rw [peakEndpoints_contains_iff]
  simpa [fourContactRectangle,rectangle,RationalBox.contains,peakLower,peakUpper] using h i

theorem canonicalPinnedMaximum_tiny {u : Fin 3 → ℝ}
    (hbox : (fourContactRectangle 2 2 0).contains u)
    (hmax : IsPinnedMaximum (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2))) :
    ∀ i, |u i - peakRationalCenter i| < 1 / (10^55 : ℝ) :=
  canonicalMaximum_tiny u (canonicalMaximum_encloses hbox) (pinnedMaximum_height_bound hmax)

private theorem pinnedMaximum_symmetry_base {x y z a b c : ℂ}
    (h : IsPinnedMaximum x y z)
    (hO : (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
      (x,y,z) = (conj a,conj b,conj c) ∨ (x,y,z) = (conj b,conj a,-conj c)) :
    IsPinnedMaximum a b c := by
  have h0 : IsPinnedMaximum ((x,y,z) : ℂ × ℂ × ℂ).1 (x,y,z).2.1 (x,y,z).2.2 := h
  rcases hO with h|h|h|h <;> rw [h] at h0
  · exact h0
  · simpa only [neg_neg] using pinnedMaximum_swap _ _ _ h0
  · simpa only [starRingEnd_self_apply] using pinnedMaximum_conj _ _ _ h0
  · simpa using pinnedMaximum_conj _ _ _ (pinnedMaximum_swap _ _ _ h0)

theorem pinnedMaximum_four_iff_of_certified
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0))) :
    ∃ a b c : ℂ, LinearIndependent ℂ ((orbitLift a b c) : Fin 4 → Fin 4 → ℂ) ∧
      ∀ x y z : ℂ, IsPinnedMaximum x y z ↔
        (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
        (x,y,z) = (conj a,conj b,conj c) ∨ (x,y,z) = (conj b,conj a,-conj c) := by
  obtain ⟨u, huo, hum⟩ := canonicalPinnedMaximum_of_certified hc
  have hu := canonicalMaximum_encloses huo
  let a := chart 2 (u 0)
  let b := chart 2 (u 1)
  let c := chart 0 (u 2)
  refine ⟨a,b,c,orbitLift_independent_in_rectangle u hu,fun x y z => ?_⟩
  constructor
  · intro h
    obtain ⟨v, hvo, hv⟩ := maximum_orbit_localized_of_certified hc x y z
      h.1 h.2.1 h.2.2.1 h.2.2.2
    have hvm : IsPinnedMaximum (chart 2 (v 0)) (chart 2 (v 1)) (chart 0 (v 2)) :=
      pinnedMaximum_symmetry_base h hv
    have he : v = u := canonicalPeak_unique (canonicalMaximum_encloses hvo) hu
      (pinnedMaximum_height_bound hvm) (pinnedMaximum_height_bound hum)
    simpa only [a,b,c,he] using hv
  · intro hv
    have h0 : IsPinnedMaximum a b c := hum
    have hp : IsPinnedMaximum (conj a) (conj b) (conj c) := pinnedMaximum_conj _ _ _ h0
    change IsPinnedMaximum ((x,y,z) : ℂ × ℂ × ℂ).1 (x,y,z).2.1 (x,y,z).2.2
    rcases hv with h|h|h|h <;> rw [h]
    · exact h0
    · exact pinnedMaximum_swap _ _ _ h0
    · exact hp
    · exact pinnedMaximum_swap _ _ _ hp

end Tridisk.FreeCoordinate
