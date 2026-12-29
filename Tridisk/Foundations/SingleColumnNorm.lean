import Tridisk.Foundations.QuadraticVariational

/-! Restricting the bilinear program to a single column gives the scalar
polydisk norm. -/

namespace Tridisk

open scoped ENNReal

/-- The column-norm constraint for one coordinate is exactly the scalar
closed-polydisk constraint. -/
private theorem singleColumn_subunit_iff {d : ℕ} (u : Fin d → Fin 1 → ℂ) :
    (∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) ↔ (fun i => u i 0) ∈ ClosedPolydisk d := by
  constructor
  · intro h i
    have hi := h i
    rw [Fin.sum_univ_one] at hi
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hi)
  · intro h i
    have hi := (sq_le_sq₀ (norm_nonneg (u i 0)) zero_le_one).mpr (h i)
    simpa only [Fin.sum_univ_one, one_pow] using hi

theorem eval_eq_singleColumnPairing {d : ℕ} (A : Fin d → Fin d → ℂ)
    (u : Fin d → Fin 1 → ℂ) :
    MvPolynomial.eval (fun i => u i 0) (quadraticPolynomial A) = quadraticPairing A u := by
  simp only [eval_quadraticPolynomial, quadraticPairing, Fin.sum_univ_one]

/-- Exact scalar-norm interpretation of the one-dimensional bilinear models. -/
theorem singleColumnPairingNorm_eq_polydiskNorm {d : ℕ} (A : Fin d → Fin d → ℂ) :
    sSup {r | ∃ u : Fin d → Fin 1 → ℂ,
      (∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) ∧ r = ENNReal.ofReal ‖quadraticPairing A u‖} =
      polydiskNorm (quadraticPolynomial A) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    let z : ClosedPolydisk d := ⟨_, (singleColumn_subunit_iff u).mp hu⟩
    rw [← eval_eq_singleColumnPairing]
    exact le_iSup (fun w : ClosedPolydisk d =>
      ENNReal.ofReal ‖MvPolynomial.eval w.val (quadraticPolynomial A)‖) z
  · refine iSup_le fun z => ?_
    let u (i : Fin d) (_ : Fin 1) := z.val i
    have hu := (singleColumn_subunit_iff u).mpr z.property
    change ENNReal.ofReal ‖MvPolynomial.eval (fun i => u i 0) (quadraticPolynomial A)‖ ≤ _
    rw [eval_eq_singleColumnPairing]
    exact le_sSup ⟨u, hu, rfl⟩

end Tridisk
