import Tridisk.Foundations.Norms
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite complex coordinates for the second-order corners of a Hilbert-space tuple. -/

namespace Tridisk

open scoped InnerProduct InnerProductSpace

variable {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two finite families have common finite coordinates. The first family uses
conjugated coordinates, so the scalar pairing is a bilinear sum. -/
theorem exists_bilinear_coordinates (u v : ι → E) :
    ∃ n ≤ 2 * Fintype.card ι, ∃ X Y : ι → Fin n → ℂ,
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = ‖u i‖ ^ 2) ∧
      (∀ i, ∑ k, ‖Y i k‖ ^ 2 = ‖v i‖ ^ 2) ∧
      (∀ i j, ∑ k, X i k * Y j k = ⟪u i, v j⟫_ℂ) := by
  classical
  let w : ι ⊕ ι → E := Sum.elim u v
  let S := Submodule.span ℂ (Set.range w)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let u' (i : ι) : S := ⟨u i, Submodule.subset_span ⟨Sum.inl i, rfl⟩⟩
  let v' (j : ι) : S := ⟨v j, Submodule.subset_span ⟨Sum.inr j, rfl⟩⟩
  let b := stdOrthonormalBasis ℂ S
  have hn : Module.finrank ℂ S ≤ 2 * Fintype.card ι := by
    change Module.finrank ℂ (Submodule.span ℂ (Set.range w)) ≤ _
    rw [two_mul, ← Fintype.card_sum]
    exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le w)
  refine ⟨_, hn, (fun i k => ⟪u' i, b k⟫_ℂ), (fun j k => ⟪b k, v' j⟫_ℂ), ?_, ?_, ?_⟩
  · intro i
    simp_rw [norm_inner_symm (u' i)]
    exact b.sum_sq_norm_inner (u' i)
  · intro j
    exact b.sum_sq_norm_inner (v' j)
  · intro i j
    exact b.sum_inner_mul_inner (u' i) (v' j)

variable [CompleteSpace E]

/-- Given subunit input and output vectors, all second-order corners of a
commuting contraction tuple factor through two finite families of subunit columns. -/
theorem exists_operatorCorner_coordinates {d : ℕ} (T : ContractionTuple d E)
    (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ n ≤ 2 * d, ∃ X Y : Fin d → Fin n → ℂ,
      (∀ i, ∑ k, ‖X i k‖ ^ 2 ≤ 1) ∧
      (∀ i, ∑ k, ‖Y i k‖ ^ 2 ≤ 1) ∧
      (∀ i j, ∑ k, X i k * Y j k = ⟪y, (T.operator i * T.operator j) x⟫_ℂ) := by
  obtain ⟨n, hn, X, Y, hX, hY, hXY⟩ :=
    exists_bilinear_coordinates (fun i : Fin d => ((T.operator i)†) y) (fun j : Fin d => T.operator j x)
  refine ⟨n, by simpa using hn, X, Y, ?_, ?_, ?_⟩
  · intro i
    rw [hX i, ← one_pow 2, sq_le_sq₀ (norm_nonneg _) zero_le_one]
    calc
      _ ≤ ‖(T.operator i)†‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖T.operator i‖ * ‖y‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 := by simpa using mul_le_mul (T.contractive i) hy (norm_nonneg y) zero_le_one
  · intro j
    rw [hY j, ← one_pow 2, sq_le_sq₀ (norm_nonneg _) zero_le_one]
    calc
      _ ≤ ‖T.operator j‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 := by simpa using mul_le_mul (T.contractive j) hx (norm_nonneg x) zero_le_one
  · intro i j
    rw [hXY i j, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.mul_apply]

end Tridisk
