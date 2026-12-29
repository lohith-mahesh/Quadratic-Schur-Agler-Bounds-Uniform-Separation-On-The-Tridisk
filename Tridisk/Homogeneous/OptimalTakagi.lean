import Tridisk.Homogeneous.NormalizedOptimalGram
import Tridisk.Homogeneous.TakagiWeighting
import Tridisk.Homogeneous.TriangleCoordinates

/-! Extract the weighted unitary form from a nondegenerate normalized
quadratic on the tridisk. -/

namespace Tridisk

open Matrix
open scoped ENNReal Matrix

private theorem exists_tridisk_rankTwo_gram_factor
    (K : Matrix (RealGramIndex 3) (RealGramIndex 3) ℝ)
    (hK : K.PosSemidef) (hr : K.rank = 2) :
    ∃ R : Matrix (Fin 2) (RealGramIndex 3) ℝ,
      K = Rᴴ * R ∧ LinearIndependent ℝ (fun i => R i) := by
  obtain ⟨F, G, hF, hGF⟩ :
      ∃ F : Matrix (RealGramIndex 3) (Fin 2) ℝ, ∃ G : Matrix (Fin 2) (RealGramIndex 3) ℝ,
      K = F * Fᴴ ∧ G * F = 1 := by
    rw [← hr]
    exact exists_fullColumnFactor_of_posSemidef hK
  have hleft (x : Fin 2 → ℝ) : G *ᵥ (F *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hGF, Matrix.one_mulVec]
  have hEinj : Function.Injective F.mulVecLin := by
    intro x y h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h
    exact (hleft x).symm.trans ((congrArg (fun z => G *ᵥ z) h).trans (hleft y))
  refine ⟨Fᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hF
  have hi := (Pi.basisFun ℝ (Fin 2)).linearIndependent.map' F.mulVecLin
    (LinearMap.ker_eq_bot.mpr hEinj)
  simpa only [Function.comp_def, Pi.basisFun_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
    using hi

private theorem eval_of_inverseSqrtNormalize (A W : Matrix (Fin 3) (Fin 3) ℂ)
    (d s : Fin 3 → ℝ) (hd : ∀ j, 0 < d j)
    (hW : inverseSqrtNormalize d A = Wᵀ * Matrix.diagonal (fun i => (s i : ℂ)) * W) :
    ∀ z : Fin 3 → ℂ,
      MvPolynomial.eval z (quadraticPolynomial A) =
        ∑ i, (s i : ℂ) * weightedUnitaryCoordinates W d z i ^ 2 := by
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))
  have hRecover : A = D * inverseSqrtNormalize d A * D := by
    ext i j
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change A i j = (Real.sqrt (d i) : ℂ) *
      (((Real.sqrt (d i))⁻¹ : ℝ) * A i j * ((Real.sqrt (d j))⁻¹ : ℝ)) * (Real.sqrt (d j) : ℂ)
    push_cast
    have hi : (Real.sqrt (d i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd i)).ne'
    have hj : (Real.sqrt (d j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hd j)).ne'
    field_simp [hi,hj]
    <;> ring
  have hDT : Dᵀ = D := by simp [D]
  have hA : A = (W * D)ᵀ * Matrix.diagonal (fun i => (s i : ℂ)) * (W * D) := by
    rw [hRecover, hW, Matrix.transpose_mul, hDT]
    simp only [Matrix.mul_assoc]
  intro z
  have hY : (W * D) *ᵥ z = weightedUnitaryCoordinates W d z := by
    rw [← Matrix.mulVec_mulVec, weightedUnitaryCoordinates]
    apply congrArg (fun v : Fin 3 → ℂ => W *ᵥ v)
    funext j
    exact Matrix.mulVec_diagonal _ _ _
  rw [hA, eval_quadratic_congruence, hY]

/-- Strictly nondegenerate normalized quadratics have the weighted Takagi
normal form, and the third weight vanishes when the coefficient rank is
at most two. -/
theorem exists_tridisk_weighted_normalForm (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (hn : schurAglerNorm (quadraticPolynomial A) = 1)
    (hs : polydiskNorm (quadraticPolynomial A) < 1) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ) (t r : ℝ),
      W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ (∀ j, 0 < d j) ∧ (∑ j, d j) = 1 ∧
      t ∈ Set.Icc 0 1 ∧ r ∈ Set.Ioo 0 1 ∧
      (∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1-r) * ‖W 1 j‖ ^ 2) ∧
      (∀ z : Torus 3, let Y := weightedUnitaryCoordinates W d z.val
        MvPolynomial.eval z.val (quadraticPolynomial A) = Y 0^2 + Y 1^2 + (t : ℂ) * Y 2^2) ∧
      (A.rank ≤ 2 → t = 0) := by
  have hA' (i j : Fin 3) : A i j = A j i :=
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hA).symm
  obtain ⟨K,d,hK,hRank,hd,hD,hL,_,hComp,hdiag⟩ :=
    exists_positive_rankTwo_tridisk_gram_dual A hA' hn hs
  obtain ⟨R,hKfac,hR⟩ := exists_tridisk_rankTwo_gram_factor K hK.1 hRank
  have hload (j : Fin 3) : (Rᴴ * R) (.inl j) (.inl j) + (Rᴴ * R) (.inr j) (.inr j) = 1 := by
    rw [← hKfac]
    exact hdiag j
  have htrace : Matrix.trace ((repeatedDiagonal d - quadraticBlock A) * (Rᴴ * R)) = 0 := by
    rw [← hKfac, hComp, Matrix.trace_zero]
  obtain ⟨W,t,r,hW,ht,hr,hnorm,hm,hh⟩ :=
    exists_normalized_takagi_of_complementary_gram d hd hD A hA R hR hload hL htrace
  refine ⟨W,d,t,r,hW,hd,hD,ht,hr,hm,?_,hh⟩
  intro z
  simpa [Fin.sum_univ_three, add_assoc] using eval_of_inverseSqrtNormalize A W d ![1,1,t] hd hnorm z.val

end Tridisk
