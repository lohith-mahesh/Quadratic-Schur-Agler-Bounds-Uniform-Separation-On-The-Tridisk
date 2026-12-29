import Tridisk.Homogeneous.TakagiRows
import Tridisk.Foundations.RealGramWeakDual

/-!
# Diagonal normalization of an optimal Gram

A positive dual diagonal can be scaled to the identity. The complementary
primal factor then provides fixed rows of the normalized conjugate operator.
-/

namespace Tridisk

open Matrix
open scoped Matrix

variable {n m : ℕ}

/-- The coefficient matrix after scaling by the inverse square root of the dual diagonal. -/
noncomputable def inverseSqrtNormalize (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((√(D i))⁻¹ : ℝ) * A i j * ((√(D j))⁻¹ : ℝ)

theorem inverseSqrtNormalize_isSymm (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsSymm) : (inverseSqrtNormalize D A).IsSymm := by
  ext i j
  have hij : A j i = A i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hA
  change ((√(D j))⁻¹ : ℝ) * A j i * ((√(D i))⁻¹ : ℝ) =
    ((√(D i))⁻¹ : ℝ) * A i j * ((√(D j))⁻¹ : ℝ)
  rw [hij]
  ring

theorem quadraticBlock_inverseSqrtNormalize (D : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    quadraticBlock (inverseSqrtNormalize D A) =
      repeatedDiagonal (fun j => (√(D j))⁻¹) * quadraticBlock A *
        repeatedDiagonal (fun j => (√(D j))⁻¹) := by
  ext i j
  cases i <;> cases j <;>
    simp [repeatedDiagonal, quadraticBlock, inverseSqrtNormalize, Complex.mul_re, Complex.mul_im]

private theorem inverse_diagonal_congruence (D : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    repeatedDiagonal (fun j => (√(D j))⁻¹) * repeatedDiagonal D *
      repeatedDiagonal (fun j => (√(D j))⁻¹) = 1 := by
  rw [← diagonal_one]
  simp only [repeatedDiagonal, diagonal_mul_diagonal]
  apply congrArg (Matrix.diagonal : (RealGramIndex n → ℝ) → _)
  funext j
  cases j with
  | inl j | inr j =>
    change (√(D j))⁻¹ * D j * (√(D j))⁻¹ = 1
    calc
      _ = (√(D j))⁻¹ * (√(D j) * √(D j)) * (√(D j))⁻¹ := by
        rw [Real.mul_self_sqrt (hD j).le]
      _ = 1 := by field_simp [(Real.sqrt_pos.2 (hD j)).ne']

theorem normalized_dual_slack_psd (D : Fin n → ℝ) (hD : ∀ i, 0 < D i)
    (A : Matrix (Fin n) (Fin n) ℂ) (hdual : (repeatedDiagonal D - quadraticBlock A).PosSemidef) :
    (1 - quadraticBlock (inverseSqrtNormalize D A)).PosSemidef := by
  let P := repeatedDiagonal fun j => (√(D j))⁻¹
  have hP : Pᴴ = P := by simp [P, repeatedDiagonal]
  have h := hdual.conjTranspose_mul_mul_same P
  rw [hP, Matrix.mul_sub, Matrix.sub_mul, inverse_diagonal_congruence D hD,
    ← quadraticBlock_inverseSqrtNormalize D A] at h
  exact h

/-- Weight each split-real primal row by the square root of the dual diagonal. -/
noncomputable def weightedRows (D : Fin n → ℝ)
    (R : Matrix (Fin m) (RealGramIndex n) ℝ) (i : Fin m) : EuclideanSpace ℂ (Fin n) :=
  fun j => ⟨√(D j) * R i (.inl j), √(D j) * R i (.inr j)⟩

theorem weightedRows_mass (D : Fin n → ℝ) (hD : ∀ j, 0 ≤ D j)
    (R : Matrix (Fin m) (RealGramIndex n) ℝ) (j : Fin n)
    (hload : (Rᴴ * R) (.inl j) (.inl j) + (Rᴴ * R) (.inr j) (.inr j) = 1) :
    ∑ i, ‖weightedRows D R i j‖ ^ 2 = D j := by
  have hterm (i : Fin m) : ‖weightedRows D R i j‖ ^ 2 =
      D j * (R i (.inl j) ^ 2 + R i (.inr j) ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (√(D j) * R i (.inl j)) * (√(D j) * R i (.inl j)) +
       (√(D j) * R i (.inr j)) * (√(D j) * R i (.inr j)) = _
    calc
      _ = (√(D j) * √(D j)) * (R i (.inl j) ^ 2 + R i (.inr j) ^ 2) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hD j)]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h' : (∑ i, R i (.inl j) ^ 2) + (∑ i, R i (.inr j) ^ 2) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, pow_two] using hload
  rw [h', mul_one]

private theorem complementary_columns_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : Matrix ι ι ℝ) (R : Matrix κ ι ℝ) (hL : L.PosSemidef)
    (h : Matrix.trace (L * (Rᴴ * R)) = 0) : L * Rᴴ = 0 := by
  classical
  have htrace : Matrix.trace (R * L * Rᴴ) = 0 := by
    rw [Matrix.trace_mul_comm (R * L) Rᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, h]
  have hpos : (R * L * Rᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hL.conjTranspose_mul_mul_same Rᴴ
  have hdiag (i : κ) : 0 ≤ (R * L * Rᴴ) i i := by
    simpa only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct] using
      hpos.2 (Pi.single i (1 : ℝ))
  ext i j
  let e : κ → ℝ := Pi.single j 1
  have hz : (R * L * Rᴴ) j j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hdiag i)).mp htrace j (Finset.mem_univ j)
  have he : star e ⬝ᵥ (R * L * Rᴴ) *ᵥ e = 0 := by
    simpa only [e, star_trivial, Matrix.mulVec_single_one, single_one_dotProduct] using hz
  have he' : star (Rᴴ *ᵥ e) ⬝ᵥ L *ᵥ (Rᴴ *ᵥ e) = 0 := by
    have he'' : star e ⬝ᵥ ((Rᴴ)ᴴ * L * Rᴴ) *ᵥ e = 0 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using he
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star] at he''
    exact he''
  have hc := congrFun ((hL.dotProduct_mulVec_zero_iff (Rᴴ *ᵥ e)).mp he') i
  simpa only [e, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] using hc

theorem weightedRows_fixed_of_complementarity (D : Fin n → ℝ) (hD : ∀ j, 0 < D j)
    (A : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (RealGramIndex n) ℝ)
    (hL : (repeatedDiagonal D - quadraticBlock A).PosSemidef)
    (htrace : Matrix.trace ((repeatedDiagonal D - quadraticBlock A) * (Rᴴ * R)) = 0)
    (i : Fin m) :
    (fun j => star (((inverseSqrtNormalize D A) *ᵥ (weightedRows D R i)) j)) =
      weightedRows D R i := by
  classical
  let L := repeatedDiagonal D - quadraticBlock A
  let P := repeatedDiagonal fun j => (√(D j))⁻¹
  let S := repeatedDiagonal fun j => √(D j)
  have hPS : P * S = 1 := by
    rw [← diagonal_one]
    simp only [P, S, repeatedDiagonal, diagonal_mul_diagonal]
    apply congrArg (Matrix.diagonal : (RealGramIndex n → ℝ) → _)
    funext j
    cases j with
    | inl j | inr j =>
      change (√(D j))⁻¹ * √(D j) = 1
      exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hD j)).ne'
  have hslack : P * L * P = 1 - quadraticBlock (inverseSqrtNormalize D A) := by
    change P * (repeatedDiagonal D - quadraticBlock A) * P = _
    rw [Matrix.mul_sub, Matrix.sub_mul, inverse_diagonal_congruence D hD,
      quadraticBlock_inverseSqrtNormalize]
  have hrow : L *ᵥ R i = 0 := by
    have hc := complementary_columns_eq_zero L R hL htrace
    have hi := congrArg (fun M => M *ᵥ Pi.single i 1) hc
    change (L * Rᴴ) *ᵥ Pi.single i 1 = 0 *ᵥ Pi.single i 1 at hi
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.zero_mulVec] at hi
    exact hi
  have hz : splitComplex (weightedRows D R i) = S *ᵥ R i := by
    funext j
    cases j <;> simp [S, splitComplex, weightedRows, repeatedDiagonal, Matrix.mulVec_diagonal]
  have he : (1 - quadraticBlock (inverseSqrtNormalize D A)) *ᵥ
      splitComplex (weightedRows D R i) = 0 := by
    rw [← hslack, hz, Matrix.mulVec_mulVec, Matrix.mul_assoc (P * L), hPS, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hrow, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at he
  apply splitComplex_injective
  change splitComplex (fun j => starRingEnd ℂ
    (((inverseSqrtNormalize D A) *ᵥ (weightedRows D R i)) j)) = _
  rw [← quadraticBlock_mulVec_splitComplex]
  exact (sub_eq_zero.mp he).symm

private noncomputable def weightRowLinear (D : Fin n → ℝ) :
    (RealGramIndex n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := fun j => ⟨√(D j) * z (.inl j), √(D j) * z (.inr j)⟩
  map_add' z w := by
    funext j
    apply Complex.ext <;> simp [Pi.add_apply, PiLp.add_apply, mul_add, Complex.add_re, Complex.add_im]
  map_smul' r z := by
    funext j
    apply Complex.ext <;>
      simp [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_assoc, mul_left_comm]

theorem weightedRows_linearIndependent (D : Fin n → ℝ) (hD : ∀ j, 0 < D j)
    (R : Matrix (Fin m) (RealGramIndex n) ℝ)
    (hR : LinearIndependent ℝ (fun i => R i)) :
    LinearIndependent ℝ (weightedRows D R) := by
  have hf : Function.Injective (weightRowLinear D) := by
    intro x y h
    funext k
    cases k with
    | inl j =>
      have h' := congrArg (fun v : EuclideanSpace ℂ (Fin n) => (v j).re) h
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hD j)).ne' h'
    | inr j =>
      have h' := congrArg (fun v : EuclideanSpace ℂ (Fin n) => (v j).im) h
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hD j)).ne' h'
  exact hR.map' (weightRowLinear D) (LinearMap.ker_eq_bot.mpr hf)

theorem inverseSqrtNormalize_rank (D : Fin n → ℝ) (hD : ∀ j, 0 < D j)
    (A : Matrix (Fin n) (Fin n) ℂ) : (inverseSqrtNormalize D A).rank = A.rank := by
  classical
  let P := Matrix.diagonal (fun j => (((√(D j))⁻¹ : ℝ) : ℂ))
  have he : inverseSqrtNormalize D A = P * A * P := by
    ext i j
    simp [inverseSqrtNormalize, P]
  have hP : IsUnit P.det := by
    dsimp only [P]
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      by exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (hD i)).ne')
  rw [he, Matrix.rank_mul_eq_left_of_isUnit_det P _ hP,
    Matrix.rank_mul_eq_right_of_isUnit_det P _ hP]

/-- The manuscript's weighted Takagi form, from an explicit rank-two optimal
primal factor and a positive complementary dual certificate. -/
theorem exists_normalized_takagi_of_complementary_gram (D : Fin 3 → ℝ)
    (hD : ∀ j, 0 < D j) (hDsum : ∑ j, D j = 1) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (R : Matrix (Fin 2) (RealGramIndex 3) ℝ)
    (hR : LinearIndependent ℝ (fun i => R i))
    (hload : ∀ j : Fin 3, (Rᴴ * R) (.inl j) (.inl j) + (Rᴴ * R) (.inr j) (.inr j) = 1)
    (hL : (repeatedDiagonal D - quadraticBlock A).PosSemidef)
    (htrace : Matrix.trace ((repeatedDiagonal D - quadraticBlock A) * (Rᴴ * R)) = 0) :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (t r : ℝ),
      W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ t ∈ Set.Icc 0 1 ∧ r ∈ Set.Ioo 0 1 ∧
      inverseSqrtNormalize D A = Wᵀ * Matrix.diagonal (fun i => (![(1 : ℝ), 1, t] i : ℂ)) * W ∧
      (∀ j, D j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2) ∧
      (A.rank ≤ 2 → t = 0) := by
  have hfix (i : Fin 2) : conjugateMatrixOperator (inverseSqrtNormalize D A) (weightedRows D R i) =
      weightedRows D R i := weightedRows_fixed_of_complementarity D hD A R hL htrace i
  have hmass (j : Fin 3) : D j = ∑ i, ‖weightedRows D R i j‖ ^ 2 :=
    (weightedRows_mass D (fun j => (hD j).le) R j (hload j)).symm
  obtain ⟨W, t, r, hW, ht, hr, hmat, hDmass, hRank⟩ :=
    exists_normalized_takagi_of_weighted_rows _ (inverseSqrtNormalize_isSymm D A hA)
      (normalized_dual_slack_psd D hD A hL) D hDsum (weightedRows D R)
      (weightedRows_linearIndependent D hD R hR) hfix hmass
  refine ⟨W, t, r, hW, ht, hr, hmat, hDmass, fun h => hRank ?_⟩
  rwa [inverseSqrtNormalize_rank D hD A]

end Tridisk
