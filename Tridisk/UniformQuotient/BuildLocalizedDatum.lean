import Tridisk.UniformQuotient.LocalizedData
import Tridisk.UniformQuotient.LocalizedPolynomialCoding
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! # Constructing one localized recovery datum from a near-norming strict tuple -/

open Complex
open scoped ENNReal

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The analytic hypotheses of a single localized datum follow from a strict
tuple, a slightly enlarged tuple, their respective evaluation norms, and an
inverse pair of coordinate automorphisms fitting the peak window. -/
theorem exists_buildLocalizedDatum (i : Fin d) (n : ℕ)
    (T S T' : ContractionTuple d H)
    (hT : ∀ j, ‖T.operator j‖ < 1) (hS : ∀ j, ‖S.operator j‖ < 1)
    (hT' : ∀ j, ‖T'.operator j‖ < 1)
    (ψ ψ' scaleMap : PolydiskMap d d)
    (hInverse : ∀ z, ψ'.mapOpen (ψ.mapOpen z) = z)
    (hscale : ∀ f, strictEvaluation T hT f = strictEvaluation S hS (scaleMap.pullback f))
    (hshift : ∀ f, strictEvaluation T hT (ψ.pullback f) = strictEvaluation T' hT' f)
    (hshiftInverse : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A : ContractionTuple d E) (hA : ∀ j, ‖A.operator j‖ < 1),
      ∃ (U : ContractionTuple d E) (hU : ∀ j, ‖U.operator j‖ < 1),
      ∀ f, strictEvaluation A hA (ψ'.pullback f) = strictEvaluation U hU f)
    (hwindow : ∀ w : OpenPolydisk d,
      let z := ψ.mapOpen (scaleMap.mapOpen w)
      z.val i ∈ (separatedPeak n).neighborhood ∧
      ‖encodingPeak n (z.val i) - 1‖ ≤ 3 * peakBudget n)
    (hM₀ : 0 < ‖strictEvaluation T hT‖)
    (hM : (n : ℝ) ≤ ‖strictEvaluation T hT‖)
    (hB : ‖strictEvaluation S hS‖ ≤ 2 * ‖strictEvaluation T hT‖)
    (p : Polynomial d) (hp : polydiskNorm p ≤ 1)
    (hnorming : (1 - peakBudget n) * ‖strictEvaluation T hT‖ ≤
      ‖strictEvaluation T hT (boundedPolynomial p)‖) :
    Nonempty (LocalizedDatum d i n) := by
  let A := strictEvaluation T hT
  let B := strictEvaluation S hS
  let M := ‖A‖
  let v := boundedPolynomial p
  have hv : ‖v‖ ≤ 1 :=
    (norm_boundedPolynomial_le p).trans (by
      simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hp)
  obtain ⟨dual, hdual, hdualv⟩ := exists_dual_vector'' ℂ (A v)
  let F : BoundedHolomorphic d →L[ℂ] ℂ := ((M : ℂ)⁻¹) • dual.comp A
  let G : BoundedHolomorphic d →L[ℂ] ℂ := ((M : ℂ)⁻¹) • dual.comp B
  have hnormalize (x : Operator H) : ‖((M : ℂ)⁻¹) * dual x‖ ≤ ‖x‖ / M := by
    have h := (dual.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hdual)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM₀, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hM₀.le)
  have hF (f : BoundedHolomorphic d) : ‖F f‖ ≤ ‖f‖ :=
    (hnormalize (A f)).trans ((div_le_iff₀ hM₀).mpr (by
      simpa only [mul_comm] using A.le_opNorm f))
  have hG (f : BoundedHolomorphic d) : ‖G f‖ ≤ 2 * ‖f‖ :=
    (hnormalize (B f)).trans ((div_le_iff₀ hM₀).mpr (by
      have h := (B.le_opNorm f).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      exact h.trans_eq (by dsimp [M, A]; ring)))
  have hFV : F v = ((‖A v‖ / M : ℝ) : ℂ) := by
    change ((M : ℂ)⁻¹) * dual (A v) = _
    rw [hdualv, Complex.ofReal_div, div_eq_inv_mul] <;> rfl
  have hnV : ‖F v - 1‖ ≤ peakBudget n := by
    have hUpper : ‖A v‖ / M ≤ 1 :=
      (div_le_one hM₀).mpr ((A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    have hLower : 1 - peakBudget n ≤ ‖A v‖ / M := (le_div_iff₀ hM₀).mpr hnorming
    rw [hFV, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hUpper)]
    linarith
  let Q : LocalRecovery d :=
    ⟨F, G, ψ, scaleMap, v, hF, hG, fun f ↦ by
      change ((M : ℂ)⁻¹) * dual (A f) = ((M : ℂ)⁻¹) * dual (B (scaleMap.pullback f))
      rw [show A f = B (scaleMap.pullback f) from hscale f], hv⟩
  let atom := holomorphicProduct (boundedPolynomial (encodingPeakPolynomial n i)) (ψ'.pullback v)
  have hatomF : atom ∈ finiteSchurAgler d :=
    holomorphicProduct_mem_finiteSchurAgler (boundedPolynomial_mem_finiteSchurAgler _)
      (PolydiskMap.pullback_mem_finiteSchurAgler ψ' hshiftInverse (boundedPolynomial_mem_finiteSchurAgler p))
  have hatom (z : OpenPolydisk d) : atom.val z = encodingPeak n (z.val i) * v.val (ψ'.mapOpen z) := by
    simp only [atom, holomorphicProduct_apply, boundedPolynomial_apply, eval_encodingPeakPolynomial,
      PolydiskMap.pullback_apply]
  refine ⟨⟨M, Q, atom, hM, hatomF, ?_, hnV, ?_, ?_⟩⟩
  · intro z
    rw [hatom, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((v.val.norm_coe_le_norm _).trans hv)
  · intro w
    obtain ⟨h₁, h₂⟩ := hwindow w
    exact ⟨h₁, by rw [hatom, hInverse], h₂⟩
  · intro f C hf
    change ‖F (ψ.pullback f)‖ ≤ C / M
    have h := hnormalize (A (ψ.pullback f))
    have he : ‖A (ψ.pullback f)‖ ≤ C := by
      rw [show A (ψ.pullback f) = strictEvaluation T' hT' f from hshift f]
      exact hf H T' hT'
    exact h.trans (div_le_div_of_nonneg_right he hM₀.le)

end Tridisk.UniformQuotient

