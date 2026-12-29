import Tridisk.Foundations.RealGramProgram

/-! Every feasible diagonal dual certificate is an upper bound. Strong duality
and the extremal rank estimate are separate statements. -/

namespace Tridisk

open scoped ENNReal Matrix

private theorem trace_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) : 0 ≤ K.trace := by
  classical
  apply Finset.sum_nonneg
  intro i _
  have h := hK.2 (Pi.single i 1)
  simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] using h

private theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {L K : Matrix ι ι ℝ} (hL : L.PosSemidef) (hK : K.PosSemidef) :
    0 ≤ Matrix.trace (L * K) := by
  classical
  let S := hK.sqrt
  have hS : Sᴴ = S := hK.posSemidef_sqrt.isHermitian
  have h := trace_nonneg_of_posSemidef (hL.conjTranspose_mul_mul_same S)
  rw [hS, Matrix.trace_mul_cycle, show S * S = K from hK.sqrt_mul_self,
    Matrix.trace_mul_comm] at h
  exact h

/-- Repeat each diagonal weight on the real and imaginary coordinates. -/
noncomputable def repeatedDiagonal {d : ℕ} (w : Fin d → ℝ) :
    Matrix (RealGramIndex d) (RealGramIndex d) ℝ :=
  Matrix.diagonal (Sum.elim w w)

theorem schurAglerNorm_le_of_diagonal_certificate {d : ℕ}
    (A : Fin d → Fin d → ℂ) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hdual : (repeatedDiagonal w - quadraticBlock A).PosSemidef) :
    schurAglerNorm (quadraticPolynomial A) ≤ ENNReal.ofReal (∑ i, w i) := by
  classical
  rw [schurAglerNorm_realGramProgram]
  refine sSup_le ?_
  rintro _ ⟨K, hK, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have h := trace_mul_nonneg_of_posSemidef hdual hK.1
  rw [Matrix.sub_mul, Matrix.trace_sub] at h
  rw [realGramScore_eq_trace A hK.1.isHermitian]
  have htrace :
      Matrix.trace (repeatedDiagonal w * K) =
        ∑ i, w i * (K (.inl i) (.inl i) + K (.inr i) (.inr i)) := by
    simp only [Matrix.trace, Matrix.diag, repeatedDiagonal, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib]
  exact (sub_nonneg.mp h).trans (htrace.le.trans (Finset.sum_le_sum
    (fun i _ => mul_le_of_le_one_right (hw i) (hK.2 i))))

end Tridisk
