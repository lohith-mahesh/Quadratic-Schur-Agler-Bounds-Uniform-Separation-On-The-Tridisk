import Tridisk.FiniteMoments.PinnedTower
import Tridisk.FiniteMoments.SinePolynomialCorners
import Tridisk.FiniteMoments.PinnedMaximum

/-! # The pinned moment squeeze for quadratics -/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace ENNReal

variable {d N : ℕ} {G : Gram d N}

private noncomputable def clippedMonomial (hG : IsPinnedGram G) (m : Fin d →₀ ℕ) :
    GramHilbert hG.posSemidef :=
  if h : degree (m : Exponent d) ≤ N then pinnedBasis hG ⟨m, h⟩ else 0

private theorem pinnedMomentVector_support (hG : IsPinnedGram G) (p : Polynomial d)
    (hp : p.totalDegree ≤ N) :
    pinnedMomentVector hG p = p.sum fun m a => a • clippedMonomial hG m := by
  classical
  rw [pinnedMomentVector, polynomialVector]
  simp only [MvPolynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegree : degree (m : Exponent d) ≤ N :=
    (length_monomialWord m ▸ monomialWord_length_le_totalDegree hm).trans hp
  change (gramKernel G).mkQ
      (if h : degree (m : Exponent d) ≤ N then Pi.single ⟨m, h⟩ (p.coeff m) else 0) = _
  rw [dif_pos hdegree, clippedMonomial, dif_pos hdegree, pinnedBasis]
  change _ = (p.coeff m) • ((gramKernel G).mkQ (Pi.single ⟨m, hdegree⟩ 1) : GramSpace G)
  rw [← map_smul]
  congr 1
  ext a
  by_cases ha : a = ⟨(m : Exponent d), hdegree⟩ <;> simp [Pi.single_apply, ha]

private theorem pinned_vector_squeeze (hG : IsPinnedGram G) (hN : 3 ≤ N)
    (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    ENNReal.ofReal ‖pinnedMomentVector hG p‖ ≤
      ENNReal.ofReal (1 / Real.cos (Real.pi / N)) * finiteCoefficientTest (N - 1) p := by
  classical
  let S := pinnedTower hG
  let V := pinnedMomentVector hG p
  let c := Real.cos (Real.pi / N)
  let M := sineMass N
  let A := S.averagedEvaluation p
  by_cases hV : V = 0
  · change ENNReal.ofReal ‖V‖ ≤ _
    simp [hV]
  have hVpos : 0 < ‖V‖ := norm_pos_iff.mpr hV
  let y := ((‖V‖ : ℂ)⁻¹) • V
  have hyn : ‖y‖ = 1 := by
    simp [y, norm_smul, Complex.norm_real, Real.norm_of_nonneg hVpos.le, hVpos.ne']
  have hy : y ∈ pinnedGrade hG 2 :=
    Submodule.smul_mem _ _ (pinnedMomentVector_mem_grade hG p hp)
  have hcorner (m : Fin d →₀ ℕ) (hm : m ∈ p.support) (i : Fin N)
      (hi : i.val + 1 < N) (hw : i.val + (monomialWord m).length < N) :
      ⟪towerOutput hG y hy i, ((monomialWord m).map S.lift).prod (towerUnit hG) i⟫_ℂ =
        ⟪y, clippedMonomial hG m⟫_ℂ := by
    rw [towerWordCorner hG _ i hi hw y hy, clippedMonomial,
      dif_pos (show degree (m : Exponent d) ≤ N by rw [← length_monomialWord m]; omega)]
    congr 2
    exact Subtype.ext (wordExponent_monomialWord m)
  have hsum : (p.sum fun m a => a * ⟪y, clippedMonomial hG m⟫_ℂ) = ⟪y, V⟫_ℂ := by
    change _ = ⟪y, pinnedMomentVector hG p⟫_ℂ
    rw [pinnedMomentVector_support hG p (hp.trans (by omega))]
    simp [MvPolynomial.sum_def, inner_sum, inner_smul_right]
  have hnormInner : ‖⟪y, V⟫_ℂ‖ = ‖V‖ := by
    simp only [y, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hVpos.le]
    field_simp [hVpos.ne']; ring
  have h := S.sineCorner_norm_le A (towerUnit hG) (towerOutput hG y hy)
    (fun i => (towerUnit_norm hG i).le) (towerOutput_norm_le hG y hy hyn.le)
  have hf := S.averagedEvaluation_corner p hp (towerUnit hG) (towerOutput hG y hy)
    (fun m => ⟪y, clippedMonomial hG m⟫_ℂ) hcorner
  change ‖⟪S.sineCopy 1 (towerOutput hG y hy), S.averagedEvaluation p
      (S.sineCopy 0 (towerUnit hG))⟫_ℂ‖ ≤ M * ‖A‖ at h
  rw [hf, hsum, norm_mul, hnormInner, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (cosineGrade_pos hN).le (sineMass_pos hN).le)] at h
  have hc : 0 < c := cosineGrade_pos hN
  have hM : 0 < M := sineMass_pos hN
  have hsmall : M * (‖V‖ * c) ≤ M * ‖A‖ := by
    change c * M * ‖V‖ ≤ M * ‖A‖ at h
    linarith
  have hfin : ‖V‖ ≤ (1 / c) * ‖A‖ := by
    rw [one_div, mul_comm c⁻¹, ← div_eq_mul_inv]
    exact (le_div_iff₀ hc).mpr (le_of_mul_le_mul_left hsmall hM)
  calc
    _ ≤ ENNReal.ofReal ((1 / c) * ‖A‖) := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal (1 / c) * ENNReal.ofReal ‖A‖ :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_left' (S.averagedEvaluation_norm_le (Npos := hN) p) _

/-- Proposition 5.1: the finite nilpotent and partial tests squeeze the
Schur–Agler norm, with exact relative factor sec(π/N). -/
theorem pinnedMoment_squeeze (hN : 3 ≤ N) (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    finiteCoefficientTest (N - 1) p ≤ schurAglerNorm p ∧
      schurAglerNorm p ≤ pinnedNorm N p ∧
      pinnedNorm N p ≤ ENNReal.ofReal (1 / Real.cos (Real.pi / N)) *
        finiteCoefficientTest (N - 1) p := by
  refine ⟨finiteCoefficientTest_le _ p, schurAglerNorm_le_pinnedNorm p (hp.trans (by omega)), ?_⟩
  refine iSup_le fun K => ?_
  change ENNReal.ofReal (Real.sqrt (gramEnergy K.val (polynomialVector N p))) ≤ _
  rw [← pinnedMomentVector_norm_sq K.property p, Real.sqrt_sq (norm_nonneg _)]
  exact pinned_vector_squeeze K.property hN p hp

end Tridisk.FiniteMoments
