import Tridisk.Foundations.Norms
import Mathlib.Data.List.FinRange

/-! The sum of the absolute coefficients bounds every contraction evaluation.
In particular the Schur–Agler norm of a polynomial is finite. -/

namespace Tridisk

open scoped ENNReal

private theorem norm_list_prod_le_one {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1)
    (l : List R) (h : ∀ x ∈ l, ‖x‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => exact h1
  | cons a l ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (h _ (by simp)) (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))
        (norm_nonneg _) zero_le_one).trans (by simp))

theorem evaluation_norm_le_coefficientSum {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Polynomial d) (T : ContractionTuple d E) :
    ‖evaluate p T‖ ≤ ∑ m ∈ p.support, ‖p.coeff m‖ := by
  classical
  rw [evaluate, MvPolynomial.sum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_smul_le (p.coeff m) (List.ofFn fun i : Fin d => T.operator i ^ m i).prod).trans
    (mul_le_of_le_one_right (norm_nonneg (p.coeff m)) ?_)
  rw [List.ofFn_eq_map]
  apply norm_list_prod_le_one (R := Operator E)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  have hl : ‖T.operator i‖ ^ m i ≤ 1 := pow_le_one₀ (norm_nonneg _) (T.contractive i)
  by_cases h : m i = 0
  · simpa only [h, pow_zero] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  · exact (norm_pow_le' _ (Nat.pos_of_ne_zero h)).trans hl

theorem schurAglerNorm_le_coefficientSum {d : ℕ} (p : Polynomial d) :
    schurAglerNorm p ≤ ENNReal.ofReal (∑ m ∈ p.support, ‖p.coeff m‖) := by
  refine sSup_le ?_
  rintro _ ⟨E, g, h, _, T, rfl⟩
  exact ENNReal.ofReal_le_ofReal (evaluation_norm_le_coefficientSum p T)

theorem schurAglerNorm_lt_top {d : ℕ} (p : Polynomial d) : schurAglerNorm p < ⊤ :=
  (schurAglerNorm_le_coefficientSum p).trans_lt ENNReal.ofReal_lt_top

end Tridisk
