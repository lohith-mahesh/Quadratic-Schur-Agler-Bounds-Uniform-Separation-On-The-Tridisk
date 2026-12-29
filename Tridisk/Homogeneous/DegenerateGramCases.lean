import Tridisk.Foundations.BidiskInequality
import Tridisk.Foundations.RealGramDuality
import Tridisk.Foundations.RankOneGram
import Mathlib.Algebra.MvPolynomial.Rename

/-! The two cases of the tridisk reduction that need no triangle geometry:
a vanishing diagonal dual weight and an optimal Gram of rank at most one. -/

namespace Tridisk

open scoped ENNReal Matrix

private def ContractionTuple.reindex {d n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : ContractionTuple n E)
    (e : Fin d → Fin n) : ContractionTuple d E where
  operator i := T.operator (e i)
  contractive i := T.contractive (e i)
  commutes i j := T.commutes (e i) (e j)

private theorem evaluate_rename {d n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : ContractionTuple n E) (p : Polynomial d) (e : Fin d → Fin n) :
    evaluate (MvPolynomial.rename e p) T = evaluate p (T.reindex e) := by
  have h : (evaluationHom T).comp (MvPolynomial.rename e) = evaluationHom (T.reindex e) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ContractionTuple.reindex]
  simpa only [AlgHom.comp_apply, evaluationHom_eq_evaluate] using
    congrArg (fun f : Polynomial d →ₐ[ℂ] Operator E => f p) h

/-- Adding unused variables does not increase the operator norm. -/
theorem schurAglerNorm_rename_le {d n : ℕ} (p : Polynomial d) (e : Fin d → Fin n) :
    schurAglerNorm (MvPolynomial.rename e p) ≤ schurAglerNorm p := by
  refine sSup_le ?_
  rintro _ ⟨E, g, h, hc, T, rfl⟩
  letI := g
  letI := h
  letI := hc
  rw [evaluate_rename]
  exact evaluation_le_schurAglerNorm p (T.reindex e)

private theorem polydiskNorm_le_rename_succAbove {d : ℕ} (p : Polynomial d) (i : Fin (d + 1)) :
    polydiskNorm p ≤ polydiskNorm (MvPolynomial.rename i.succAbove p) := by
  refine iSup_le fun z => ?_
  let w : ClosedPolydisk (d + 1) := ⟨i.insertNth 0 z.val, fun j => by
    cases j using i.succAboveCases
    · simp
    · simpa only [Fin.insertNth_apply_succAbove] using z.property _⟩
  have hw : w.val ∘ i.succAbove = z.val := Fin.insertNth_comp_succAbove i 0 z.val
  have h := le_iSup (fun v : ClosedPolydisk (d + 1) =>
    ENNReal.ofReal ‖MvPolynomial.eval v.val (MvPolynomial.rename i.succAbove p)‖) w
  rwa [MvPolynomial.eval_rename, hw] at h

private theorem quadraticPolynomial_delete_zero {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → ℂ)
    (i : Fin (d + 1)) (hrow : ∀ j, A i j = 0) (hcol : ∀ j, A j i = 0) :
    quadraticPolynomial A = MvPolynomial.rename i.succAbove
      (quadraticPolynomial (fun j k => A (i.succAbove j) (i.succAbove k))) := by
  unfold quadraticPolynomial
  rw [Fin.sum_univ_succAbove _ i]
  simp only [hrow, MvPolynomial.C_0, zero_mul, Finset.sum_const_zero, zero_add,
    map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succAbove _ i]
  simp [hcol]

/-- A zero dual weight forces a tridisk quadratic into the bidisk, where
the two norms agree. -/
theorem tridisk_norm_eq_of_zero_dualWeight (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (w : Fin 3 → ℝ)
    (hdual : (repeatedDiagonal w - quadraticBlock A).PosSemidef)
    (i : Fin 3) (hi : w i = 0) :
    schurAglerNorm (quadraticPolynomial A) = polydiskNorm (quadraticPolynomial A) := by
  have hcol := coefficient_eq_zero_of_dualWeight_eq_zero A w hdual hi
  have hrow (j : Fin 3) := (hA i j).trans (hcol j)
  rw [quadraticPolynomial_delete_zero A i hrow hcol]
  apply le_antisymm ?_ (polydiskNorm_le_schurAglerNorm _)
  exact (schurAglerNorm_rename_le _ _).trans
    ((schurAglerNorm_eq_polydiskNorm_bidisk _).le.trans (polydiskNorm_le_rename_succAbove _ _))

/-- If a maximizing real Gram has rank at most one, the scalar norm is
already the full Schur–Agler norm. -/
theorem quadratic_norm_eq_of_rankOne_optimum {d : ℕ} (A : Fin d → Fin d → ℂ)
    (K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ)
    (hK : IsQuadraticGram K) (hr : K.rank ≤ 1)
    (hopt : schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal (realGramScore A K)) :
    schurAglerNorm (quadraticPolynomial A) = polydiskNorm (quadraticPolynomial A) := by
  refine le_antisymm ?_ (polydiskNorm_le_schurAglerNorm _)
  rw [hopt, ← rankOneRealGramNorm_eq_polydiskNorm]
  exact le_sSup ⟨K, hK, hr, rfl⟩

end Tridisk
