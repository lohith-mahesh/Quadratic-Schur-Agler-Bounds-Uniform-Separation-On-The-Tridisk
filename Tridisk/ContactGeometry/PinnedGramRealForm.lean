import Tridisk.ContactGeometry.PinnedGramSupportingNormal

namespace Tridisk.ContactGeometry

open Tridisk.FiniteMoments Module Set
open scoped InnerProductSpace ENNReal ComplexConjugate

variable {N : ℕ} {G : Gram 3 N}

private noncomputable def pinnedCoefficientMoment (hG : IsPinnedGram G) :
    TridiskQuadraticCoefficients →ₗ[ℝ] GramHilbert hG.posSemidef :=
  ((polynomialMomentLinear hG.posSemidef).comp quadraticCoefficientPolynomial).restrictScalars ℝ

/-- The real symmetric bilinear form of the pinned moment matrix in the
ordinary tridisk coefficient chart, including its zero padding. -/
noncomputable def pinnedGramRealForm (hG : IsPinnedGram G) :
    TridiskQuadraticCoefficients →ₗ[ℝ] TridiskQuadraticCoefficients →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun p q => (⟪pinnedCoefficientMoment hG p,pinnedCoefficientMoment hG q⟫_ℂ).re)
    (by intros; simp only [map_add,inner_add_left,Complex.add_re])
    (by intros; simp only [map_smul,inner_smul_left_eq_smul,Complex.smul_re])
    (by intros; simp only [map_add,inner_add_right,Complex.add_re])
    (by intros; simp only [map_smul,inner_smul_right_eq_smul,Complex.smul_re])

theorem pinnedGramRealForm_apply (hG : IsPinnedGram G) (p q : TridiskQuadraticCoefficients) :
    pinnedGramRealForm hG p q =
      (⟪pinnedMomentVector hG (quadraticCoefficientPolynomial p),
        pinnedMomentVector hG (quadraticCoefficientPolynomial q)⟫_ℂ).re := rfl

theorem pinnedGramRealForm_symm (hG : IsPinnedGram G) (p q : TridiskQuadraticCoefficients) :
    pinnedGramRealForm hG p q = pinnedGramRealForm hG q p := by
  rw [pinnedGramRealForm_apply,pinnedGramRealForm_apply]
  exact inner_re_symm (𝕜 := ℂ) (pinnedMomentVector hG (quadraticCoefficientPolynomial p))
    (pinnedMomentVector hG (quadraticCoefficientPolynomial q))

theorem pinnedGramRealForm_diag (hG : IsPinnedGram G) (p : TridiskQuadraticCoefficients) :
    pinnedGramRealForm hG p p = gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)) := by
  rw [pinnedGramRealForm_apply]
  change RCLike.re ⟪pinnedMomentVector hG (quadraticCoefficientPolynomial p),
    pinnedMomentVector hG (quadraticCoefficientPolynomial p)⟫_ℂ = _
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), pinnedMomentVector_norm_sq]

theorem pinnedGramRealForm_eq_normal (hG : IsPinnedGram G) (p q : TridiskQuadraticCoefficients)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p))) :
    pinnedGramRealForm hG p q =
      pinnedGramRealForm hG p p * pinnedGramSupportingNormal hG p q := by
  rw [pinnedGramRealForm_diag,pinnedGramSupportingNormal_apply,← pinnedGramPairing_apply hG,
    pinnedGramRealForm_apply, mul_div_cancel₀ _ ht.ne']
  rfl

/-- Global maximality in the scalar unit ball bounds the diagonal energy on
any torus ball, with the exact square of its radius as scale factor. -/
theorem pinnedGramRealForm_diag_le_of_torus_bound (hG : IsPinnedGram G)
    (p q : TridiskQuadraticCoefficients) (A : ℝ)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hatt : ∀ H : Gram 3 N, IsPinnedGram H →
      gramEnergy H (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ a : Polynomial 3, a.totalDegree ≤ 2 → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ pinnedNorm N (quadraticCoefficientPolynomial p))
    (hQ : ∀ z : Torus 3, ‖contactCoeffEval z.val q‖ ^ 2 ≤ A) :
    pinnedGramRealForm hG q q ≤ A * pinnedGramRealForm hG p p := by
  let P := quadraticCoefficientPolynomial p
  let Q := quadraticCoefficientPolynomial q
  let u := pinnedMomentVector hG P
  let v := pinnedMomentVector hG Q
  have hPu : ‖u‖ ^ 2 = gramEnergy G (polynomialVector N P) := pinnedMomentVector_norm_sq hG P
  have hQv : ‖v‖ ^ 2 = gramEnergy G (polynomialVector N Q) := pinnedMomentVector_norm_sq hG Q
  have hu : 0 < ‖u‖ := by
    change 0 < gramEnergy G (polynomialVector N P) at ht
    nlinarith [norm_nonneg u]
  have heq := pinnedNorm_eq_of_attains hG P hatt
  have hv := pinnedMomentVector_le_scalar_mul_of_max hG P Q (quadraticCoefficientPolynomial_degree q) hu
    (fun a ha hball => (hmax a ha hball).trans_eq heq)
  have hQs : (polydiskNorm Q).toReal ^ 2 ≤ A := by
    obtain ⟨z,hz⟩ := exists_torus_norming_point Q
    rw [← polydiskNorm_eq_torusNorm] at hz
    rw [hz, ENNReal.toReal_ofReal (norm_nonneg _)]
    simpa [Q] using hQ z
  rw [pinnedGramRealForm_diag,pinnedGramRealForm_diag,← hPu,← hQv]
  calc
    _ ≤ ((polydiskNorm Q).toReal * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    _ = (polydiskNorm Q).toReal ^ 2 * ‖u‖ ^ 2 := by ring
    _ ≤ A * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hQs (sq_nonneg _)

/-- Any finite enumeration of the contacts carries nonnegative supporting
weights for the bilinear form of a maximizing pinned Gram. -/
theorem pinnedGramRealForm_exists_contact_weights {ι : Type} [Fintype ι]
    (hG : IsPinnedGram G) (p : TridiskQuadraticCoefficients)
    (z : ι → TorusContact (quadraticCoefficientPolynomial p)) (hz : Function.Surjective z)
    (hp : polydiskNorm (quadraticCoefficientPolynomial p) ≤ 1)
    (ht : 0 < gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hatt : ∀ H : Gram 3 N, IsPinnedGram H →
      gramEnergy H (polynomialVector N (quadraticCoefficientPolynomial p)) ≤
        gramEnergy G (polynomialVector N (quadraticCoefficientPolynomial p)))
    (hmax : ∀ a : Polynomial 3, a.totalDegree ≤ 2 → polydiskNorm a ≤ 1 →
      pinnedNorm N a ≤ pinnedNorm N (quadraticCoefficientPolynomial p)) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      ∀ q, pinnedGramRealForm hG p q =
        pinnedGramRealForm hG p p *
          ∑ i, μ i * (conj (contactCoeffEval (z i).val.val p) *
            contactCoeffEval (z i).val.val q).re := by
  classical
  obtain ⟨hone,hdom⟩ := pinnedGramSupportingNormal_of_global_max hG p ht hatt hmax
  have hC := scalarSupportingNormal_mem_contactConvexHull p hp _ hone hdom
  let a : ι → Module.Dual ℝ TridiskQuadraticCoefficients := fun i => contactNormalAtom p (z i)
  have hr : Set.range (contactNormalAtom p) = Set.range a := by
    ext L
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨i,rfl⟩ := hz w
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨z i,rfl⟩
  rw [hr, convexHull_range_eq_exists_affineCombination] at hC
  obtain ⟨s,w,hw₀,hw₁,hw₂⟩ := hC
  rw [Finset.affineCombination_eq_linear_combination s a w hw₁] at hw₂
  let μ : ι → ℝ := fun i => if i ∈ s then w i else 0
  refine ⟨μ, fun i => ?_, ?_, fun q => ?_⟩
  · dsimp [μ]
    split_ifs with hi
    · exact hw₀ i hi
    · exact le_rfl
  · simpa only [μ,Finset.sum_ite_mem,Finset.univ_inter] using hw₁
  · have hv := congrArg (fun L : Module.Dual ℝ TridiskQuadraticCoefficients => L q) hw₂
    have hv' : (∑ i ∈ s, w i * (contactNormalAtom p (z i) q)) =
        pinnedGramSupportingNormal hG p q := by
      simpa only [a,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        ContinuousLinearMap.coe_coe] using hv
    rw [pinnedGramRealForm_eq_normal hG p q ht,← hv']
    congr 1
    simp only [μ,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,
      contactNormalAtom_apply]

end Tridisk.ContactGeometry
