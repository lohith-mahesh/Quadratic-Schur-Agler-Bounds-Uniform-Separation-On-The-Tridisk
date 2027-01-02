import Tridisk.ContactGeometry.SupportingNormalBounds
import Tridisk.FiniteMoments.PinnedMaximum
import Tridisk.FiniteMoments.CoefficientMoments
import Tridisk.Foundations.TorusMaximum

namespace Tridisk.FiniteMoments

open Matrix MvPolynomial
open scoped InnerProductSpace ENNReal Matrix ComplexOrder

variable {d N : ℕ} {G : Gram d N}

/-- The complex Gram pairing with the fixed polynomial in the conjugate-linear slot. -/
noncomputable def pinnedGramPairing (hG : IsPinnedGram G) (p : Polynomial d) :
    Polynomial d →ₗ[ℂ] ℂ :=
  (innerSL ℂ (pinnedMomentVector hG p)).toLinearMap.comp (polynomialMomentLinear hG.posSemidef)

theorem pinnedGramPairing_apply (hG : IsPinnedGram G) (p q : Polynomial d) :
    pinnedGramPairing hG p q =
      star (G *ᵥ polynomialVector N p) ⬝ᵥ polynomialVector N q := by
  change ⟪pinnedMomentVector hG p, pinnedMomentVector hG q⟫_ℂ = _
  rw [pinnedMomentVector, pinnedMomentVector, Submodule.mkQ_apply, Submodule.mkQ_apply,
    gramHilbert_inner_mk]
  rw [Matrix.star_mulVec, hG.posSemidef.isHermitian.eq, Matrix.dotProduct_mulVec]

theorem pinnedMomentVector_le_scalar_mul_of_max (hG : IsPinnedGram G) (p q : Polynomial d)
    {kDegree : ℕ} (hq : q.totalDegree ≤ kDegree)
    (hp' : 0 < ‖pinnedMomentVector hG p‖)
    (hmax : ∀ a : Polynomial d, a.totalDegree ≤ kDegree → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ ENNReal.ofReal ‖pinnedMomentVector hG p‖) :
    ‖pinnedMomentVector hG q‖ ≤ (polydiskNorm q).toReal * ‖pinnedMomentVector hG p‖ := by
  have hqTop : polydiskNorm q ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top q).ne
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  let r : ℝ := s / ‖pinnedMomentVector hG p‖
  have hr : (polydiskNorm q).toReal < r := (lt_div_iff₀ hp').2 hs
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  let k : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hnorm : ‖k‖ = r⁻¹ := by
    rw [show k = ((r⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr0.le)]
  have hunit : polydiskNorm (k • q) ≤ 1 := by
    unfold polydiskNorm
    refine iSup_le fun z => ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
    rw [show eval z.val (k • q) = k • eval z.val q from
      (MvPolynomial.aeval z.val).toLinearMap.map_smul k q, norm_smul, hnorm]
    have hv : ‖eval z.val q‖ ≤ (polydiskNorm q).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hqTop).mp (le_iSup (fun w : ClosedPolydisk d =>
        ENNReal.ofReal ‖eval w.val q‖) z)
    exact (inv_mul_le_one₀ hr0).2 (hv.trans hr.le)
  have h := (pinnedMoment_le_pinnedNorm hG (k • q)).trans (hmax _ ((MvPolynomial.totalDegree_smul_le _ _).trans hq) hunit)
  rw [ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h
  change ‖polynomialMomentLinear hG.posSemidef (k • q)‖ ≤ _ at h
  rw [map_smul, norm_smul, hnorm] at h
  have h' := (inv_mul_le_iff₀ hr0).mp h
  change ‖pinnedMomentVector hG q‖ ≤ _
  exact h'.trans (by dsimp [r]; rw [div_mul_cancel₀ _ hp'.ne'])

end Tridisk.FiniteMoments

namespace Tridisk.ContactGeometry

open Tridisk.FiniteMoments Matrix Module
open scoped InnerProductSpace ENNReal Matrix ComplexOrder

variable {N : ℕ} {G : Gram 3 N}

/-- The real supporting-normal candidate represented on coefficient vectors
by (G p / (p^* G p)), with zero padding to degree (N). -/
noncomputable def pinnedGramSupportingNormal (hG : IsPinnedGram G)
    (p : TridiskQuadraticCoefficients) : QuadraticRealNormal :=
  LinearMap.toContinuousLinearMap
    ((gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))⁻¹ •
      Complex.reLm.comp (((pinnedGramPairing hG (quadraticCoefficientPolynomial p)).comp
        quadraticCoefficientPolynomial).restrictScalars ℝ))

theorem pinnedGramSupportingNormal_apply (hG : IsPinnedGram G)
    (p q : TridiskQuadraticCoefficients) :
    pinnedGramSupportingNormal hG p q =
      (star (G *ᵥ polynomialVector N (quadraticCoefficientPolynomial p)) ⬝ᵥ
          polynomialVector N (quadraticCoefficientPolynomial q)).re /
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)) := by
  rw [← pinnedGramPairing_apply hG]
  simp [pinnedGramSupportingNormal, div_eq_inv_mul, mul_comm]

/-- At a global pinned maximizer, the normalized Gram pairing is a scalar
supporting normal. Attainment and global maximality are separate hypotheses. -/
theorem pinnedGramSupportingNormal_of_global_max (hG : IsPinnedGram G)
    (p : TridiskQuadraticCoefficients)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hatt : ∀ H : Gram 3 N, IsPinnedGram H →
      gramEnergy H (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ a : Polynomial 3, a.totalDegree ≤ 2 → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ pinnedNorm N (quadraticCoefficientPolynomial p)) :
    pinnedGramSupportingNormal hG p p = 1 ∧
      ∀ q, pinnedGramSupportingNormal hG p q ≤
        (polydiskNorm (quadraticCoefficientPolynomial q)).toReal := by
  let P := quadraticCoefficientPolynomial p
  let u := pinnedMomentVector hG P
  have hsq : ‖u‖ ^ 2 = gramEnergy G (polynomialVector N P) :=
    pinnedMomentVector_norm_sq hG P
  have hu : 0 < ‖u‖ := by
    change 0 < gramEnergy G (polynomialVector N P) at ht
    nlinarith [norm_nonneg u]
  have heq := pinnedNorm_eq_of_attains hG P hatt
  constructor
  · rw [pinnedGramSupportingNormal_apply, ← pinnedGramPairing_apply hG]
    change RCLike.re ⟪u,u⟫_ℂ / gramEnergy G (polynomialVector N P) = 1
    rw [← hsq, ← norm_sq_eq_re_inner (𝕜 := ℂ) u]
    exact div_self (pow_ne_zero 2 hu.ne')
  · intro q
    let Q := quadraticCoefficientPolynomial q
    have hQ := pinnedMomentVector_le_scalar_mul_of_max hG P Q
      (quadraticCoefficientPolynomial_degree q) hu
      (fun a ha hball => (hmax a ha hball).trans_eq heq)
    rw [pinnedGramSupportingNormal_apply, ← pinnedGramPairing_apply hG]
    change (⟪u,pinnedMomentVector hG Q⟫_ℂ).re /
        gramEnergy G (polynomialVector N P) ≤ (polydiskNorm Q).toReal
    apply (div_le_iff₀ ht).2
    rw [← hsq]
    calc
      (⟪u,pinnedMomentVector hG Q⟫_ℂ).re ≤ ‖⟪u,pinnedMomentVector hG Q⟫_ℂ‖ :=
        Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖pinnedMomentVector hG Q‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * ((polydiskNorm Q).toReal * ‖u‖) :=
        mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _ = (polydiskNorm Q).toReal * ‖u‖ ^ 2 := by ring

/-- The nineteen-contact theorem applies to the normal of an actual
maximizing pinned Gram, not only to an abstract supporting functional. -/
theorem pinnedGramSupportingNormal_support_nineteen (hG : IsPinnedGram G)
    (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p) ≤ 1)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hatt : ∀ H : Gram 3 N, IsPinnedGram H →
      gramEnergy H (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ a : Polynomial 3, a.totalDegree ≤ 2 → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ pinnedNorm N (quadraticCoefficientPolynomial p)) :
    ∃ S : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ⊆
        Set.range (contactNormalAtom p) ∧
      (pinnedGramSupportingNormal hG p).toLinearMap ∈
        convexHull ℝ (S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧
      S.card ≤ 19 := by
  obtain ⟨hone,hdom⟩ := pinnedGramSupportingNormal_of_global_max hG p ht hatt hmax
  exact scalarSupportingNormal_support_nineteen p hp _ hone hdom

/-- The same optimizing Gram normal has at most sixteen contacts under the
square and lower-term hypotheses of the refined support bound. -/
theorem pinnedGramSupportingNormal_support_sixteen (hG : IsPinnedGram G)
    (p : TridiskQuadraticCoefficients)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p) ≤ 1)
    (hSquares : ∀ j, p (squareCoefficientSlot j) ≠ 0)
    (hLower : ∃ i, (∑ j, quadraticExponent i j) < 2 ∧ p i ≠ 0)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hatt : ∀ H : Gram 3 N, IsPinnedGram H →
      gramEnergy H (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ a : Polynomial 3, a.totalDegree ≤ 2 → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ pinnedNorm N (quadraticCoefficientPolynomial p)) :
    ∃ S : Finset (Module.Dual ℝ TridiskQuadraticCoefficients),
      (S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ⊆
        Set.range (contactNormalAtom p) ∧
      (pinnedGramSupportingNormal hG p).toLinearMap ∈
        convexHull ℝ (S : Set (Module.Dual ℝ TridiskQuadraticCoefficients)) ∧
      S.card ≤ 16 := by
  obtain ⟨hone,hdom⟩ := pinnedGramSupportingNormal_of_global_max hG p ht hatt hmax
  exact scalarSupportingNormal_support_sixteen p hp hSquares hLower _ hone hdom

end Tridisk.ContactGeometry
