import Tridisk.FreeCoordinate.FourContactLocalization
import Tridisk.FreeCoordinate.ChartSymmetry

/-! Each torus maximizer has an orbit representative in the single
retained first-quadrant slice rectangle. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates.BernsteinCube
open scoped ComplexConjugate

private theorem canonical_maximum_region
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (x y : ℂ) (t : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : ‖pinnedValue (manuscriptCoefficients 22) (samplePoint 0) (samplePoint 1) (samplePoint 2)‖ ≤
      ‖pinnedValue (manuscriptCoefficients 22) x y (chart 0 t)‖) :
    ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
      x = chart 2 (u 0) ∧ y = chart 2 (u 1) ∧ t = u 2 := by
  obtain ⟨r, a, ha, rfl⟩ := exists_chart x hx
  obtain ⟨s, b, hb, rfl⟩ := exists_chart y hy
  let u : Fin 3 → ℝ := ![a,b,t]
  have hu (i : Fin 3) : u i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> assumption
  have hl := chart_maximum_localized_of_witness r s 0 u hu (hc r s) hm
  have hr : r = 2 ∧ s = 2 := by
    by_contra hn
    have h := (hl 0).1
    rw [fourContactRectangle, if_neg (fun hh => (by decide : ¬ (0 : Fin 4) = 3) hh.2.2),
      if_neg (fun hh => (by decide : ¬ (0 : Fin 4) = 1) hh.2.2),
      if_neg (fun h => hn ⟨h.1,h.2.1⟩),
      if_neg (fun hh => (by decide : ¬ (0 : Fin 4) = 2) hh.2.2)] at h
    have h₀ := (hu 0).2
    norm_num at h
    linarith
  obtain ⟨rfl,rfl⟩ := hr
  exact ⟨u, hl, rfl,rfl,rfl⟩

/-- Orbit-localization in Appendix B.1, from the sixteen representative
certificate checks. Either simultaneous conjugation or swap-negation,
or both, sends a maximal point to the given rectangle. -/
theorem maximum_orbit_localized_of_certified
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : ∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      ‖pinnedValue (manuscriptCoefficients 22) a b c‖ ≤
        ‖pinnedValue (manuscriptCoefficients 22) x y z‖) :
    ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
      let a := chart 2 (u 0)
      let b := chart 2 (u 1)
      let c := chart 0 (u 2)
      (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
        (x,y,z) = (conj a,conj b,conj c) ∨
        (x,y,z) = (conj b,conj a,-conj c) := by
  have htest (i : Fin 3) : ‖samplePoint i‖ = 1 := chart_norm _ _
  let sampleNorm := ‖pinnedValue (manuscriptCoefficients 22) (samplePoint 0) (samplePoint 1) (samplePoint 2)‖
  specialize hm _ _ _ (htest 0) (htest 1) (htest 2)
  obtain ⟨r,t,ht,rfl⟩ := exists_chart z hz
  fin_cases r
  · obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_maximum_region hc x y t hx hy ht hm
    exact ⟨u,hu,Or.inl (by rw [ha,hb,← hc']; rfl)⟩
  · have hz' := chart_conj_one t ht
    have h := manuscriptPinned_swap_negate (22 : ℤ) (conj x) (conj y) (conj (chart 1 t))
    rw [manuscriptPinned_conj, hz', neg_neg] at h
    have hm' : sampleNorm ≤ ‖pinnedValue (manuscriptCoefficients 22) (conj y) (conj x)
        (chart 0 ((1-t)/(1+t)))‖ := by
      rw [h, Complex.norm_conj]
      exact hm
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_maximum_region hc (conj y) (conj x) _
      (by simpa using hy) (by simpa using hx) (reflect_mem t ht) hm'
    refine ⟨u,hu,Or.inr (Or.inr (Or.inr ?_))⟩
    have hz'' : chart 1 t = -conj (chart 0 ((1-t)/(1+t))) := by
      simpa using congrArg conj hz'
    change (x,y,chart 1 t) = (conj (chart 2 (u 1)),conj (chart 2 (u 0)),-conj (chart 0 (u 2)))
    rw [← hc', ← hb, ← ha, ← hz'']
    simp
  · have h := manuscriptPinned_swap_negate (22 : ℤ) x y (chart 2 t)
    rw [chart_two, neg_neg] at h
    have hm' : sampleNorm ≤ ‖pinnedValue (manuscriptCoefficients 22) y x (chart 0 t)‖ := by
      rw [h, ← chart_two t]
      exact hm
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_maximum_region hc y x t hy hx ht hm'
    refine ⟨u,hu,Or.inr (Or.inl ?_)⟩
    change (x,y,chart 2 t) = (chart 2 (u 1),chart 2 (u 0),-chart 0 (u 2))
    rw [← hb, ← ha, ← hc', chart_two]
  · have hz' := chart_conj_three t ht
    have hm' : sampleNorm ≤ ‖pinnedValue (manuscriptCoefficients 22) (conj x) (conj y)
        (chart 0 ((1-t)/(1+t)))‖ := by
      simpa only [← hz', manuscriptPinned_conj, Complex.norm_conj] using hm
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_maximum_region hc (conj x) (conj y) _
      (by simpa using hx) (by simpa using hy) (reflect_mem t ht) hm'
    refine ⟨u,hu,Or.inr (Or.inr (Or.inl ?_))⟩
    change (x,y,chart 3 t) = (conj (chart 2 (u 0)),conj (chart 2 (u 1)),conj (chart 0 (u 2)))
    rw [← ha, ← hb, ← hc', ← hz']
    simp

end Tridisk.FreeCoordinate

