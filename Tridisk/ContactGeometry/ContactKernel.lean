import Tridisk.ContactGeometry.RealContactChart
import Tridisk.ContactGeometry.ContactCorrection

/-! Matching three square coefficients leaves a vector supported on the
invertible minor. Consequently the selected rows detect the entire kernel. -/

namespace Tridisk.ContactGeometry

open Tridisk.Certificates.ContactMinor
open scoped Matrix

def squareColumn (i : Fin 3) : Fin 17 := ⟨i.val + 4, by omega⟩

theorem columns_or_square (j : Fin 17) :
    j ∈ Set.range columns ∨ j ∈ Set.range squareColumn := by
  change (∃ i, columns i = j) ∨ ∃ i, squareColumn i = j
  revert j
  decide

theorem chartVector_square (r : ℝ) (a : Fin 3 → ℝ) (i : Fin 3) :
    chartVector r a (squareColumn i) = a i := by
  fin_cases i <;> rfl

theorem selected_contact_kernel (h : Fin 17 → ℝ) :
    selectedContactRows (contactMatrix *ᵥ h) = 0 ↔
      h = chartVector (Real.sqrt 13) (fun i => h (squareColumn i)) := by
  let k := chartVector (Real.sqrt 13) (fun i => h (squareColumn i))
  have hk : contactMatrix *ᵥ k = 0 := real_chart_in_kernel _
  constructor
  · intro hh
    let x : Fin 14 → ℝ := fun i => h (columns i) - k (columns i)
    have hdiff : insertMinorColumns x = h-k := by
      funext j
      rcases columns_or_square j with hj | hj
      · obtain ⟨i, rfl⟩ := hj
        rw [insertMinorColumns_at]
        rfl
      · obtain ⟨i, rfl⟩ := hj
        have hnot : squareColumn i ∉ Set.range columns := by
          have all : ∀ (i : Fin 3) (j : Fin 14), columns j ≠ squareColumn i := by decide
          rintro ⟨j, hj⟩
          exact all i j hj
        rw [insertMinorColumns_off x hnot]
        simp [k, chartVector_square]
    have hx : minor *ᵥ x = 0 := by
      rw [← minor_mulVec_insert, hdiff, Matrix.mulVec_sub, hk, sub_zero, hh]
    have hz : x = 0 := minor_injective (by simpa using hx)
    have hinsert : insertMinorColumns (0 : Fin 14 → ℝ) = 0 := by
      funext j
      simp [insertMinorColumns]
    rw [hz, hinsert] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  · intro hh
    rw [show h = k from hh, hk]
    rfl

theorem full_contact_kernel (h : Fin 17 → ℝ) :
    contactMatrix *ᵥ h = 0 ↔
      h = chartVector (Real.sqrt 13) (fun i => h (squareColumn i)) := by
  constructor
  · intro hh
    apply (selected_contact_kernel h).mp
    rw [hh]
    rfl
  · intro hh
    rw [hh]
    exact real_chart_in_kernel _

theorem certified_contact_decomposition (h : Fin 17 → ℝ)
    (hrow : ∀ i, |(contactMatrix *ᵥ h) i| ≤ (47*60000 : ℝ) * ε^2) :
    ∃ k e : Fin 17 → ℝ, h = k+e ∧ contactMatrix *ᵥ k = 0 ∧
      Real.sqrt (∑ j : Fin 17, (e j)^2) ≤ 30000000 * ε^2 := by
  obtain ⟨e, he, hnorm⟩ := contact_correction h hrow
  refine ⟨h-e, e, by simp, ?_, hnorm⟩
  exact (full_contact_kernel _).2 ((selected_contact_kernel _).1 he)

end Tridisk.ContactGeometry
