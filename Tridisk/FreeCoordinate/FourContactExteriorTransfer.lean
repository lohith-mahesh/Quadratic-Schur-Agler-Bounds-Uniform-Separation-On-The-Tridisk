import Tridisk.FreeCoordinate.ExteriorThreshold
import Tridisk.FreeCoordinate.ChartSymmetry

/-! Any point above the B.1 exterior threshold lies in the canonical
retained box or one of its three symmetry images. This formulation does
not assume the point maximizes the base polynomial. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.BernsteinCube
open scoped ComplexConjugate

def AboveBaseThreshold (x y z : ℂ) : Prop :=
  (fourThresholdNum : ℝ) / fourThresholdDen ≤
    Complex.normSq (FreeCoordinate.pinnedValue (manuscriptCoefficients 22) x y z)

def InBaseContactOrbit (x y z : ℂ) : Prop :=
  ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
    let a := chart 2 (u 0)
    let b := chart 2 (u 1)
    let c := chart 0 (u 2)
    (x,y,z) = (a,b,c) ∨ (x,y,z) = (b,a,-c) ∨
      (x,y,z) = (conj a,conj b,conj c) ∨
      (x,y,z) = (conj b,conj a,-conj c)

private theorem canonical_above_threshold
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (x y : ℂ) (t : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : AboveBaseThreshold x y (chart 0 t)) :
    ∃ u : Fin 3 → ℝ, (fourContactRectangle 2 2 0).contains u ∧
      x = chart 2 (u 0) ∧ y = chart 2 (u 1) ∧ t = u 2 := by
  obtain ⟨r, a, ha, rfl⟩ := exists_chart x hx
  obtain ⟨s, b, hb, rfl⟩ := exists_chart y hy
  let u : Fin 3 → ℝ := ![a,b,t]
  have hu (i : Fin 3) : u i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> assumption
  have hl : (fourContactRectangle r s 0).contains u := by
    by_contra hout
    exact (not_lt_of_ge hm) (chart_normSq_strict_exterior r s 0 u hu hout (hc r s))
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

theorem above_threshold_orbit_of_certified
    (hc : ∀ r s, OutsideWitness (fourContactRectangle r s 0) RationalBox.unit
      (coefficientTable (rationalDefect (manuscriptCoefficients 22) fourThresholdNum fourThresholdDen r s 0)))
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hm : AboveBaseThreshold x y z) : InBaseContactOrbit x y z := by
  obtain ⟨r,t,ht,rfl⟩ := exists_chart z hz
  fin_cases r
  · obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_above_threshold hc x y t hx hy ht hm
    exact ⟨u,hu,Or.inl (by rw [ha,hb,← hc']; rfl)⟩
  · have hz' := chart_conj_one t ht
    have h := manuscriptPinned_swap_negate (22 : ℤ) (conj x) (conj y) (conj (chart 1 t))
    rw [manuscriptPinned_conj, hz', neg_neg] at h
    have hm' : AboveBaseThreshold (conj y) (conj x) (chart 0 ((1-t)/(1+t))) := by
      unfold AboveBaseThreshold at *
      rwa [h, Complex.normSq_conj]
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_above_threshold hc (conj y) (conj x) _
      (by simpa using hy) (by simpa using hx) (reflect_mem t ht) hm'
    refine ⟨u,hu,Or.inr (Or.inr (Or.inr ?_))⟩
    have hz'' : chart 1 t = -conj (chart 0 ((1-t)/(1+t))) := by
      simpa using congrArg conj hz'
    change (x,y,chart 1 t) = (conj (chart 2 (u 1)),conj (chart 2 (u 0)),-conj (chart 0 (u 2)))
    rw [← hc', ← hb, ← ha, ← hz'']
    simp
  · have h := manuscriptPinned_swap_negate (22 : ℤ) x y (chart 2 t)
    rw [chart_two, neg_neg] at h
    have hm' : AboveBaseThreshold y x (chart 0 t) := by
      unfold AboveBaseThreshold at *
      rw [h, ← chart_two t]
      exact hm
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_above_threshold hc y x t hy hx ht hm'
    refine ⟨u,hu,Or.inr (Or.inl ?_)⟩
    change (x,y,chart 2 t) = (chart 2 (u 1),chart 2 (u 0),-chart 0 (u 2))
    rw [← hb, ← ha, ← hc', chart_two]
  · have hz' := chart_conj_three t ht
    have hm' : AboveBaseThreshold (conj x) (conj y) (chart 0 ((1-t)/(1+t))) := by
      unfold AboveBaseThreshold at *
      simpa only [← hz', manuscriptPinned_conj, Complex.normSq_conj] using hm
    obtain ⟨u,hu,ha,hb,hc'⟩ := canonical_above_threshold hc (conj x) (conj y) _
      (by simpa using hx) (by simpa using hy) (reflect_mem t ht) hm'
    refine ⟨u,hu,Or.inr (Or.inr (Or.inl ?_))⟩
    change (x,y,chart 3 t) = (conj (chart 2 (u 0)),conj (chart 2 (u 1)),conj (chart 0 (u 2)))
    rw [← ha, ← hb, ← hc', ← hz']
    simp

end Tridisk.FreeCoordinate.FourContact
