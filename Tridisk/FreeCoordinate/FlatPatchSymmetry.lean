import Tridisk.FreeCoordinate.FlatPatchWide

/-! Swap-negation and conjugation reduce the flat exterior to the sixteen
Cayley charts whose third rotation is zero. -/

namespace Tridisk.FreeCoordinate

open Complex Certificates.BernsteinCube
open scoped ComplexConjugate

theorem flatPinned_swap (x y z : ℂ) :
    pinnedValue flatIntegerCoefficients y x (-z) = pinnedValue flatIntegerCoefficients x y z := by
  unfold flatIntegerCoefficients
  rw [pinned_flat_sample,pinned_flat_sample]
  ring

theorem flatPinned_conj (x y z : ℂ) :
    pinnedValue flatIntegerCoefficients (conj x) (conj y) (conj z) =
      conj (pinnedValue flatIntegerCoefficients x y z) := by
  unfold flatIntegerCoefficients
  simp [pinned_flat_sample,Complex.conj_ofNat]

def FlatCanonicalExterior : Prop :=
  ∀ r s : Fin 4, OutsideWitness (flatCanonicalRetained r s) RationalBox.unit
    (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s 0))

theorem flatPoint_bound_of_canonical (hext : FlatCanonicalExterior)
    (x y z : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ) := by
  have h (x y : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) :
      ‖pinnedValue flatIntegerCoefficients x y (chart 0 c)‖ ≤ (flatScaledValue : ℝ) := by
    obtain ⟨r, a, ha, rfl⟩ := exists_chart x hx
    obtain ⟨s, b, hb, rfl⟩ := exists_chart y hy
    let u : Fin 3 → ℝ := ![a,b,c]
    have hu (i : Fin 3) : u i ∈ Set.Icc (0:ℝ) 1 := by fin_cases i <;> assumption
    refine flatContact_chart_bound_of_local (flatCanonicalRetained r s) r s 0 u hu ?_ (hext r s)
    intro hloc
    by_cases hr : r=2 ∧ s=2
    · obtain ⟨rfl,rfl⟩ := hr
      exact flatContact_wide_bound u (by simpa [flatCanonicalRetained] using hloc)
    · exact flatContact_retained_bound r s 0 u hu (by simpa [flatCanonicalRetained,hr] using hloc)
  obtain ⟨r, c, hc, ech⟩ := exists_chart z hz
  rw [← ech]
  fin_cases r
  · exact h x y hx hy c hc
  · have hb := h (conj y) (conj x) (by simpa) (by simpa) _ (reflect_mem c hc)
    have he : pinnedValue flatIntegerCoefficients (conj y) (conj x)
          (chart 0 ((1-c)/(1+c))) = conj (pinnedValue flatIntegerCoefficients x y (chart 1 c)) := by
      rw [← flatPinned_conj, ← flatPinned_swap (conj x) (conj y) (conj (chart 1 c)),
        chart_conj_one c hc, neg_neg]
    rwa [he, Complex.norm_conj] at hb
  · have hb := h y x hy hx c hc
    change ‖pinnedValue flatIntegerCoefficients x y (chart 2 c)‖ ≤ (flatScaledValue : ℝ)
    rw [chart_two, ← flatPinned_swap x y (-chart 0 c), neg_neg]
    exact hb
  · have hb := h (conj x) (conj y) (by simpa) (by simpa) _ (reflect_mem c hc)
    rw [← chart_conj_three c hc,flatPinned_conj,Complex.norm_conj] at hb
    exact hb

end Tridisk.FreeCoordinate
