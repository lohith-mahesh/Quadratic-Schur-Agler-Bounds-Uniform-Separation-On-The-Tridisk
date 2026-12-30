import Tridisk.FreeCoordinate.CanonicalContactLocalization
import Tridisk.FreeCoordinate.PeakOrbitLift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-! Compactness, symmetry, and lift independence for the four contact
points produced by an exterior localization certificate. -/
namespace Tridisk.FreeCoordinate

open Certificates.BernsteinCube
open scoped ComplexConjugate

def IsPinnedMaximum (x y z : ℂ) : Prop :=
  ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
    ‖pinnedValue (manuscriptCoefficients 22) a b c‖ ≤
      ‖pinnedValue (manuscriptCoefficients 22) x y z‖

set_option maxHeartbeats 600000 in
theorem pinnedMaximum_exists : ∃ x y z : ℂ, IsPinnedMaximum x y z := by
  let K : Set ℂ := Metric.sphere 0 1
  let T : Set (ℂ × ℂ × ℂ) := K ×ˢ (K ×ˢ K)
  let V : ℂ × ℂ × ℂ → ℝ := fun X => ‖pinnedValue (manuscriptCoefficients 22) X.1 X.2.1 X.2.2‖
  have hK : IsCompact K := isCompact_sphere _ _
  have hT : IsCompact T := hK.prod (hK.prod hK)
  have hm (a : ℂ) : a ∈ K ↔ ‖a‖ = 1 := by simp [K, dist_eq_norm]
  have hn : T.Nonempty := ⟨(1,1,1), (hm 1).2 (by simp), (hm 1).2 (by simp), (hm 1).2 (by simp)⟩
  have hV : Continuous V := by
    simp only [V, manuscriptPinned_eval]
    fun_prop
  obtain ⟨⟨a,b,c⟩,habc,hmax⟩ := hT.exists_isMaxOn hn hV.continuousOn
  refine ⟨a,b,c, (hm a).1 habc.1, (hm b).1 habc.2.1, (hm c).1 habc.2.2, ?_⟩
  intro x y z hx hy hz
  have hxyz : (x,y,z) ∈ T := ⟨(hm x).2 hx,(hm y).2 hy,(hm z).2 hz⟩
  change V (x,y,z) ≤ V (a,b,c)
  exact hmax hxyz

theorem pinnedMaximum_swap (a b c : ℂ) (h : IsPinnedMaximum a b c) :
    IsPinnedMaximum b a (-c) := by
  obtain ⟨ha,hb,hc,hm⟩ := h
  refine ⟨hb, ha, by simpa, ?_⟩
  simpa only [manuscriptPinned_swap_negate] using hm

theorem pinnedMaximum_conj (a b c : ℂ) (h : IsPinnedMaximum a b c) :
    IsPinnedMaximum (conj a) (conj b) (conj c) := by
  obtain ⟨ha,hb,hc,hm⟩ := h
  exact ⟨by simpa, by simpa, by simpa, by simpa only [manuscriptPinned_conj, Complex.norm_conj] using hm⟩

theorem canonicalPinnedMaximum_of_certified
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0))) :
    ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
      IsPinnedMaximum (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2)) := by
  obtain ⟨x,y,z,hmax⟩ := pinnedMaximum_exists
  obtain ⟨u, hu, horbit⟩ := maximum_orbit_localized_of_certified hc x y z
    hmax.1 hmax.2.1 hmax.2.2.1 hmax.2.2.2
  let a := chart 2 (u 0)
  let b := chart 2 (u 1)
  let c := chart 0 (u 2)
  refine ⟨u,hu,?_⟩
  change IsPinnedMaximum a b c
  have h0 : IsPinnedMaximum ((x,y,z) : ℂ × ℂ × ℂ).1 (x,y,z).2.1 (x,y,z).2.2 := hmax
  change (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
    (x,y,z) = (conj a,conj b,conj c) ∨ (x,y,z) = (conj b,conj a,-conj c) at horbit
  rcases horbit with h|h|h|h <;> rw [h] at h0
  · exact h0
  · simpa only [neg_neg] using pinnedMaximum_swap _ _ _ h0
  · simpa only [starRingEnd_self_apply] using pinnedMaximum_conj _ _ _ h0
  · simpa using pinnedMaximum_conj _ _ _ (pinnedMaximum_swap _ _ _ h0)

theorem fourIndependentMaximizers_of_certified
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0))) :
    ∃ a b c : ℂ, IsPinnedMaximum a b c ∧ IsPinnedMaximum b a (-c) ∧
      IsPinnedMaximum (conj a) (conj b) (conj c) ∧
      IsPinnedMaximum (conj b) (conj a) (-conj c) ∧
      LinearIndependent ℂ ((orbitLift a b c) : Fin 4 → Fin 4 → ℂ) := by
  obtain ⟨u, hu, hm⟩ := canonicalPinnedMaximum_of_certified hc
  let a := chart 2 (u 0)
  let b := chart 2 (u 1)
  let c := chart 0 (u 2)
  have hk (i : Fin 3) : (peakEndpoints 2 i).Encloses peakScale (u i) := by
    rw [peakEndpoints_contains_iff]
    simpa [fourContactRectangle, rectangle, RationalBox.contains, peakLower, peakUpper] using hu i
  have hp := pinnedMaximum_conj a b c hm
  exact ⟨a,b,c,hm,pinnedMaximum_swap a b c hm,hp,pinnedMaximum_swap _ _ _ hp,
    orbitLift_independent_in_rectangle u hk⟩

end Tridisk.FreeCoordinate

