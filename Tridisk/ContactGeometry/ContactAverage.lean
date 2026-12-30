import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A zero first variation turns the one-sided scalar bounds on the
individual contact tests into two-sided bounds. -/

namespace Tridisk.ContactGeometry

open Finset

theorem contact_average_abs_bound {a : Fin 48 → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, a i ≤ u) (hs : ∑ i, a i = 0) (i : Fin 48) :
    |a i| ≤ 47*u := by
  have h' : (∑ j ∈ (univ : Finset (Fin 48)).erase i, a j) ≤
      ∑ _j ∈ (univ : Finset (Fin 48)).erase i, u :=
    sum_le_sum fun j _ => h j
  have hzero := sum_erase_add (univ : Finset (Fin 48)) a (mem_univ i)
  rw [hs] at hzero
  have hcard : ((univ : Finset (Fin 48)).erase i).card = 47 := by simp
  simp only [sum_const, hcard, nsmul_eq_mul] at h'
  norm_num at h'
  exact abs_le.mpr ⟨by linarith, by linarith [h i]⟩

end Tridisk.ContactGeometry
