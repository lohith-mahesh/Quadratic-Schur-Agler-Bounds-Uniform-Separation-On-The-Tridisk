import Tridisk.Certificates.ContactMinor

/-! Lifting a small contact residual into an ordinary coefficient
correction. The assertion that the selected rows span the full contact
map is kept separate from this estimate. -/

namespace Tridisk.ContactGeometry

open Tridisk.Certificates.ContactMinor
open Finset
open scoped Matrix

theorem columns_injective : Function.Injective columns := by decide

noncomputable def insertMinorColumns (x : Fin 14 → ℝ) (j : Fin 17) : ℝ :=
  ∑ k, if columns k = j then x k else 0

theorem insertMinorColumns_at (x : Fin 14 → ℝ) (j : Fin 14) :
    insertMinorColumns x (columns j) = x j := by
  simp [insertMinorColumns, columns_injective.eq_iff]

theorem insertMinorColumns_off (x : Fin 14 → ℝ) {j : Fin 17}
    (hj : j ∉ Set.range columns) : insertMinorColumns x j = 0 := by
  unfold insertMinorColumns
  refine sum_eq_zero fun k _ => if_neg ?_
  exact fun h => hj ⟨k, h⟩

def selectedContactRows (x : Fin 48 → ℝ) : Fin 14 → ℝ := fun i => x (rows i)

theorem minor_mulVec_insert (x : Fin 14 → ℝ) :
    selectedContactRows (contactMatrix *ᵥ insertMinorColumns x) = minor *ᵥ x := by
  classical
  funext i
  simp only [selectedContactRows, Matrix.mulVec, dotProduct, insertMinorColumns, minor,
    mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

private theorem sum_sq_insert (x : Fin 14 → ℝ) :
    ∑ j, (insertMinorColumns x j)^2 = ∑ k, (x k)^2 := by
  classical
  let f : Fin 14 ↪ Fin 17 := ⟨columns, columns_injective⟩
  calc
    _ = ∑ j ∈ univ.map f, (insertMinorColumns x j)^2 := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      have hj' : j ∉ Set.range columns := by
        rintro ⟨k, rfl⟩
        exact hj (mem_map.mpr ⟨k, mem_univ k, rfl⟩)
      simp [insertMinorColumns_off x hj']
    _ = _ := by
      rw [sum_map]
      exact sum_congr rfl fun j _ => by simp [f, insertMinorColumns_at]

theorem contact_correction (h : Fin 17 → ℝ)
    (hrow : ∀ i, |(contactMatrix *ᵥ h) i| ≤ (47*60000 : ℝ) * ε^2) :
    ∃ e : Fin 17 → ℝ,
      selectedContactRows (contactMatrix *ᵥ (h-e)) = 0 ∧
      Real.sqrt (∑ j, (e j)^2) ≤ 30000000 * ε^2 := by
  let t := selectedContactRows (contactMatrix *ᵥ h)
  obtain ⟨x, hx, hxbound⟩ := solve_minor t
  refine ⟨insertMinorColumns x, ?_, ?_⟩
  · rw [Matrix.mulVec_sub]
    funext i
    have hi := congrFun (minor_mulVec_insert x) i
    simp only [selectedContactRows, Pi.sub_apply, Pi.zero_apply]
    change t i - (contactMatrix *ᵥ insertMinorColumns x) (rows i) = 0
    have hh : (contactMatrix *ᵥ insertMinorColumns x) (rows i) = t i := hi.trans (congrFun hx i)
    rw [hh, sub_self]
  · rw [sum_sq_insert]
    have ht : maxAbs t ≤ (47*60000 : ℝ) * ε^2 :=
      (maxAbs_le_iff _ _).2 fun i => hrow (rows i)
    have hx' : maxAbs x ≤ (71/50)*(47*60000 : ℝ) * ε^2 := by
      have hh := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 71/50 by norm_num)
      exact hxbound.trans (by simpa [mul_assoc] using hh)
    have hz : 0 ≤ (71/50)*(47*60000 : ℝ) * ε^2 := by positivity
    have hs : ∑ k, (x k)^2 ≤ 14 * (((71/50)*(47*60000 : ℝ)) * ε^2)^2 := by
      calc
        _ ≤ ∑ _k : Fin 14, (((71/50)*(47*60000 : ℝ)) * ε^2)^2 :=
          sum_le_sum fun k _ => by
            rw [← sq_abs (x k)]
            exact (sq_le_sq₀ (abs_nonneg _) hz).2 ((abs_le_maxAbs _ _).trans hx')
        _ = _ := by simp
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, hs.trans ?_⟩
    nlinarith [sq_nonneg (ε^2)]

end Tridisk.ContactGeometry
