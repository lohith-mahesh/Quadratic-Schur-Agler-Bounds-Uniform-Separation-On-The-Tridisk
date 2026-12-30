import Tridisk.UniformQuotient.CodingWindow
import Tridisk.UniformQuotient.HolomorphicProduct
import Tridisk.UniformQuotient.PolydiskPullback

/-! # Localized polynomial encoding terms -/

open Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d e : ℕ}

/-- The encoding peak as a genuine polynomial in one coordinate. -/
def encodingPeakPolynomial (n : ℕ) (i : Fin d) : Polynomial d :=
  let p := separatedPeak n
  MvPolynomial.C ((1 - 2 * peakBudget n : ℝ) : ℂ) *
    (((1 + MvPolynomial.C (conj p.center) * MvPolynomial.X i) * MvPolynomial.C (1 / 2)) ^ p.power *
      ((1 - MvPolynomial.X i ^ p.cutoffDegree) * MvPolynomial.C (1 / 2)))

theorem eval_encodingPeakPolynomial (n : ℕ) (i : Fin d) (z : Coordinates d) :
    MvPolynomial.eval z (encodingPeakPolynomial n i) = encodingPeak n (z i) := by
  simp [encodingPeakPolynomial, encodingPeak, LocalizedPeak.value, polynomialPeak, peakBase,
    div_eq_mul_inv]

/-- The finite Schur–Agler subspace is closed under pointwise multiplication. -/
theorem holomorphicProduct_mem_finiteSchurAgler {f g : BoundedHolomorphic d}
    (hf : f ∈ finiteSchurAgler d) (hg : g ∈ finiteSchurAgler d) :
    holomorphicProduct f g ∈ finiteSchurAgler d := by
  obtain ⟨Cf, hCf, hF⟩ := hf
  obtain ⟨Cg, hCg, hG⟩ := hg
  refine ⟨Cf * Cg, mul_nonneg hCf hCg, fun H _ _ _ T hT ↦ ?_⟩
  change ‖strictEvaluation T hT (holomorphicProduct f g)‖ ≤ Cf * Cg
  rw [strictEvaluation_holomorphicProduct]
  exact (norm_mul_le _ _).trans (mul_le_mul (hF H T hT) (hG H T hT) (norm_nonneg _) hCf)

/-- Any pullback that admits strict tuple substitution preserves finite Schur–Agler norm. -/
theorem PolydiskMap.pullback_mem_finiteSchurAgler (u : PolydiskMap d e)
    (hsub : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : ContractionTuple d H) (hT : ∀ i, ‖T.operator i‖ < 1),
      ∃ (S : ContractionTuple e H) (hS : ∀ i, ‖S.operator i‖ < 1),
        ∀ f, strictEvaluation T hT (u.pullback f) = strictEvaluation S hS f)
    {f : BoundedHolomorphic e} (hf : f ∈ finiteSchurAgler e) :
    u.pullback f ∈ finiteSchurAgler d := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun H _ _ _ T hT ↦ ?_⟩
  obtain ⟨S, hS, he⟩ := hsub H T hT
  change ‖strictEvaluation T hT (u.pullback f)‖ ≤ C
  rw [he]
  exact hf H S hS

/-- Apply coordinate substitutions to unit-ball polynomials, then localize them with the encoding peaks. -/
def localizedPolynomialCoding (i : Fin d) (u : ℕ → PolydiskMap d d)
    (p : ℕ → Polynomial d) (hp : ∀ n, polydiskNorm (p n) ≤ 1) : PeakCoding d i where
  term n :=
    (holomorphicProduct (boundedPolynomial (encodingPeakPolynomial n i))
      ((u n).pullback (boundedPolynomial (p n)))).representative
  pointwise_bound := fun n z hz ↦ by
    let w : OpenPolydisk d := ⟨z, hz⟩
    change ‖(holomorphicProduct (boundedPolynomial (encodingPeakPolynomial n i))
      ((u n).pullback (boundedPolynomial (p n)))).representative w‖ ≤ ‖encodingPeak n (z i)‖
    simp only [BoundedHolomorphic.representative_eq, holomorphicProduct_apply, boundedPolynomial_apply,
      eval_encodingPeakPolynomial]
    rw [norm_mul]
    have hq : ‖boundedPolynomial (p n)‖ ≤ 1 :=
      (norm_boundedPolynomial_le _).trans (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hp n))
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((u n).pullback (boundedPolynomial (p n))).val.norm_coe_le_norm w |>.trans
        (((u n).pullback_norm_le _).trans hq))

end Tridisk.UniformQuotient

