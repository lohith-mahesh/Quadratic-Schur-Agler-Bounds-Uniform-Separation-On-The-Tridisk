import Tridisk.Foundations.Norms
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Data.List.FinRange

/-! For polynomial evaluation, strict tuples and closed contraction tuples
give the same supremum. This uses only continuity along radial scaling. -/

namespace Tridisk

open scoped ENNReal

noncomputable def strictSchurAglerNorm {d : ℕ} (p : Polynomial d) : ℝ≥0∞ :=
  sSup {x | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : CompleteSpace E) (T : ContractionTuple d E),
        (∀ i, ‖T.operator i‖ < 1) ∧ x = ENNReal.ofReal ‖evaluate p T‖}

theorem strictEvaluation_le {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (p : Polynomial d) (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ strictSchurAglerNorm p :=
  le_sSup ⟨E, inferInstance, inferInstance, inferInstance, T, hT, rfl⟩

private noncomputable def scaleTuple {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : ContractionTuple d E)
    (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) : ContractionTuple d E where
  operator i := (r : ℂ) • T.operator i
  contractive i := by
    calc
      _ ≤ ‖(r : ℂ)‖ * ‖T.operator i‖ := norm_smul_le _ _
      _ = r * ‖T.operator i‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      _ ≤ r := mul_le_of_le_one_right hr.1 (T.contractive i)
      _ ≤ 1 := hr.2.le
  commutes i j := by
    show ((r : ℂ) • T.operator i) * ((r : ℂ) • T.operator j) =
      ((r : ℂ) • T.operator j) * ((r : ℂ) • T.operator i)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, (T.commutes i j).eq]

private noncomputable def radialEvaluation {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Polynomial d)
    (T : ContractionTuple d E) (r : ℝ) : Operator E :=
  p.sum fun m c => c • (List.ofFn fun i : Fin d => ((r : ℂ) • T.operator i) ^ m i).prod

private theorem continuous_radialEvaluation {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Polynomial d)
    (T : ContractionTuple d E) : Continuous (radialEvaluation p T) := by
  classical
  change Continuous (fun r : ℝ =>
    p.sum fun m c => c • (List.ofFn fun i : Fin d => ((r : ℂ) • T.operator i) ^ m i).prod)
  simp only [MvPolynomial.sum_def]
  apply continuous_finset_sum
  intro m _
  apply continuous_const.smul
  simp only [List.ofFn_eq_map]
  have h (l : List (Fin d)) :
      Continuous (fun r : ℝ => (l.map fun i => ((r : ℂ) • T.operator i) ^ m i).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((Complex.continuous_ofReal.smul continuous_const).pow _).mul ih
  exact h (List.finRange d)

theorem strictSchurAglerNorm_eq_schurAglerNorm {d : ℕ} (p : Polynomial d) :
    strictSchurAglerNorm p = schurAglerNorm p := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro x ⟨E, g, h, hc, T, _, rfl⟩
    exact evaluation_le_schurAglerNorm p T
  · refine sSup_le ?_
    rintro x ⟨E, g, h, hc, T, rfl⟩
    letI := g
    letI := h
    letI := hc
    let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ‖radialEvaluation p T r‖
    have hf : Continuous f :=
      ENNReal.continuous_ofReal.comp (continuous_radialEvaluation p T).norm
    have hb : Set.Ico (0 : ℝ) 1 ⊆ {r | f r ≤ strictSchurAglerNorm p} := by
      intro r hr
      change ENNReal.ofReal ‖evaluate p (scaleTuple T r hr)‖ ≤ strictSchurAglerNorm p
      apply strictEvaluation_le
      intro i
      change ‖(r : ℂ) • T.operator i‖ < 1
      have h : ‖(r : ℂ) • T.operator i‖ ≤ r := calc
        _ ≤ ‖(r : ℂ)‖ * ‖T.operator i‖ := norm_smul_le _ _
        _ = r * ‖T.operator i‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
        _ ≤ r := mul_le_of_le_one_right hr.1 (T.contractive i)
      exact h.trans_lt hr.2
    have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hlim := closure_minimal hb (isClosed_le hf continuous_const) h1
    change ENNReal.ofReal ‖radialEvaluation p T 1‖ ≤ _ at hlim
    simpa only [radialEvaluation, Complex.ofReal_one, one_smul, evaluate] using hlim

end Tridisk
