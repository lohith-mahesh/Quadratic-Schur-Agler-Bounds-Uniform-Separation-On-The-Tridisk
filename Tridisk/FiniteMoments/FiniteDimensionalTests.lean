import Tridisk.FiniteMoments.FejerApproximation

/-! Finite-dimensional polynomial tests suffice: a failing bound is witnessed
by the finite-dimensional Gram realization of some cutoff. -/

namespace Tridisk.FiniteMoments

open scoped ENNReal

theorem schurAglerNorm_le_of_finiteDimensional_tests {d : ℕ} (p : Polynomial d) {b : ℝ≥0∞}
    (h : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (T : ContractionTuple d E), ENNReal.ofReal ‖evaluate p T‖ ≤ b) :
    schurAglerNorm p ≤ b := by
  rw [schurAglerNorm_eq_iSup_finiteCoefficientTest]
  refine iSup_le fun N => iSup_le fun G => ?_
  have hnorm := (nilpotent_norm_max N p)
  obtain ⟨H, hH, hmax, hval, _⟩ := hnorm
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (gramEnergy H (polynomialVector N p))) :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmax G.val G.property))
    _ = ENNReal.ofReal ‖evaluate p (gramTuple hH)‖ := by rw [hval]
    _ ≤ b := h _ (gramTuple hH)

end Tridisk.FiniteMoments
