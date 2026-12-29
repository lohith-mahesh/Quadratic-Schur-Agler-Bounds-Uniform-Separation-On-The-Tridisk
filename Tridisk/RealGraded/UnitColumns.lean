import Tridisk.RealGraded.Evaluation
import Tridisk.Foundations.Constants

/-!
# Unit padding of subunit real columns

One additional middle coordinate supplies a unit vector even when a given
column is zero, including when the original middle space has dimension zero.
-/

namespace Tridisk.RealGraded

open scoped BigOperators

variable {n : Type*} [Fintype n]

private noncomputable def realRadius (u : Fin 3 → n → ℝ) (i : Fin 3) : ℝ :=
  Real.sqrt (∑ k, u i k ^ 2)

private theorem realRadius_sq (u : Fin 3 → n → ℝ) (i : Fin 3) :
    realRadius u i ^ 2 = ∑ k, u i k ^ 2 := by
  unfold realRadius
  exact Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)

private noncomputable def paddedUnitColumns (u : Fin 3 → n → ℝ)
    (i : Fin 3) : n ⊕ Unit → ℝ :=
  if realRadius u i = 0 then Sum.elim (fun _ => 0) (fun _ => 1)
  else Sum.elim (fun k => u i k / realRadius u i) (fun _ => 0)

private theorem paddedUnitColumns_unit (u : Fin 3 → n → ℝ) (i : Fin 3) :
    ∑ k, paddedUnitColumns u i k ^ 2 = 1 := by
  by_cases hi : realRadius u i = 0
  · simp [paddedUnitColumns, hi, Fintype.sum_sum_type]
  · simp only [Fintype.sum_sum_type, paddedUnitColumns, if_neg hi, Sum.elim_inl, Sum.elim_inr,
      zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero]
    simp only [div_pow, ← Finset.sum_div, ← realRadius_sq]
    exact div_self (pow_ne_zero _ hi)

private theorem paddedUnitColumns_scale (u : Fin 3 → n → ℝ) (i : Fin 3) (k : n ⊕ Unit) :
    realRadius u i * paddedUnitColumns u i k = Sum.elim (u i) (fun _ => 0) k := by
  by_cases hi : realRadius u i = 0
  · cases k with
    | inl j =>
      have hsum : ∑ t, u i t ^ 2 = 0 := by rw [← realRadius_sq, hi, zero_pow (by decide)]
      have hle : u i j ^ 2 ≤ 0 := hsum ▸
        (Finset.single_le_sum (fun t _ => sq_nonneg (u i t)) (Finset.mem_univ j))
      have hj : u i j = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hi, hj]
    | inr j => simp [hi]
  · cases k with
    | inl j =>
      change realRadius u i * paddedUnitColumns u i (.inl j) = u i j
      rw [paddedUnitColumns, if_neg hi, Sum.elim_inl]
      field_simp [hi]
    | inr j => simp [paddedUnitColumns, hi]

theorem exists_unit_padding (u : Fin 3 → n → ℝ) (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) :
    ∃ (ρ : Fin 3 → ℝ) (v : Fin 3 → n ⊕ Unit → ℝ),
      (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧ (∀ i, ∑ k, v i k ^ 2 = 1) ∧
      ∀ i k, ρ i * v i k = Sum.elim (u i) (fun _ => 0) k := by
  refine ⟨realRadius u, paddedUnitColumns u, ?_, paddedUnitColumns_unit u, paddedUnitColumns_scale u⟩
  intro i
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hu i)⟩

end Tridisk.RealGraded
