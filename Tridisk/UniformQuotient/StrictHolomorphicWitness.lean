import Tridisk.UniformQuotient.PolynomialCompatibility
import Tridisk.UniformQuotient.StrictEvaluation
import Tridisk.Foundations.StrictContractions

/-! # Passing polynomial norm separation to strict holomorphic evaluations -/

open scoped ENNReal

namespace Tridisk.UniformQuotient

open FiniteMoments

/-- A polynomial in the scalar unit ball with large Schur–Agler norm yields
a large evaluation of a norm-at-most-one holomorphic function at a strict tuple. -/
theorem exists_strict_holomorphic_unit_witness {d : ℕ} (p : Polynomial d)
    (hp : polydiskNorm p ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ENNReal.ofReal C < schurAglerNorm p) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI := ip
        ∃ (_cs : CompleteSpace H) (T : ContractionTuple d H)
          (hT : ∀ i, ‖T.operator i‖ < 1) (f : BoundedHolomorphic d),
          ‖f‖ ≤ 1 ∧ C < ‖strictEvaluation T hT f‖ := by
  rw [← strictSchurAglerNorm_eq_schurAglerNorm p] at h
  change ENNReal.ofReal C < sSup _ at h
  obtain ⟨_, ⟨H, ng, ip, cs, T, hT, rfl⟩, hlarge⟩ := lt_sSup_iff.mp h
  letI := ng
  letI := ip
  letI := cs
  refine ⟨H, ng, ip, cs, T, hT, boundedPolynomial p, ?_, ?_⟩
  · apply (norm_boundedPolynomial_le p).trans
    simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hp
  · rw [strictEvaluation_apply, evaluate_boundedPolynomial]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC).mp hlarge

end Tridisk.UniformQuotient

