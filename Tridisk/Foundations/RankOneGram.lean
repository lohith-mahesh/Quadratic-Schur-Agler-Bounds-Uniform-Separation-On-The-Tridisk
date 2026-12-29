import Tridisk.Foundations.RealGramProgram
import Tridisk.Foundations.SingleColumnNorm
import Tridisk.Foundations.TorusMaximum
import Mathlib.Data.Matrix.Rank

/-! A rank-at-most-one real Gram is the scalar restriction of the
quadratic Schur–Agler program. -/

namespace Tridisk

open scoped Matrix ENNReal

private theorem exists_pos_diag_of_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) (hne : K ≠ 0) :
    ∃ j, 0 < K j j := by
  let R := hK.sqrt
  have hR : Rᴴ * R = K := by
    rw [show Rᴴ = R from hK.posSemidef_sqrt.isHermitian]
    exact hK.sqrt_mul_self
  have hRne : R ≠ 0 := by
    intro h
    apply hne
    rw [← hR, h]
    simp
  obtain ⟨i, j, hij⟩ : ∃ i j, R i j ≠ 0 := by
    by_contra! h
    apply hRne
    ext i j
    simpa using h i j
  refine ⟨j, ?_⟩
  rw [← hR, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial, ← pow_two]
  exact (sq_pos_of_ne_zero hij).trans_le (Finset.single_le_sum
    (fun k (_ : k ∈ Finset.univ) => sq_nonneg (R k j)) (Finset.mem_univ i))

/-- A rank-at-most-one real positive semidefinite matrix is an outer square. -/
theorem exists_outerSquare_of_posSemidef_rank_le_one {n : Type}
    [Fintype n] [DecidableEq n] {K : Matrix n n ℝ} (hK : K.PosSemidef)
    (hr : K.rank ≤ 1) : ∃ x : n → ℝ, K = Matrix.vecMulVec x x := by
  classical
  by_cases h0 : K = 0
  · rw [h0]
    exact ⟨0, by ext i j; simp [Matrix.vecMulVec]⟩
  obtain ⟨k, hk⟩ := exists_pos_diag_of_posSemidef hK h0
  let S := Submodule.span ℝ (Set.range K.col)
  let c (j : n) : S := ⟨K.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hc : c k ≠ 0 := by
    intro h
    have hz := congrArg (fun y : S => y.val k) h
    exact hk.ne' (by simpa [c, Matrix.col_apply] using hz)
  have hS : Module.finrank ℝ S = 1 := by
    rw [Matrix.rank_eq_finrank_span_cols] at hr
    have hp : 0 < Module.finrank ℝ S :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨c k, hc⟩
    exact le_antisymm hr hp
  let s := Real.sqrt (K k k)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hs2 : s ^ 2 = K k k := Real.sq_sqrt hk.le
  refine ⟨fun i => K i k / s, ?_⟩
  ext i j
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (c k) hc).mp hS (c j)
  have he (l : n) : a * K l k = K l j := by
    have h := congrArg (fun y : S => y.val l) ha
    simpa [c, Matrix.col_apply, smul_eq_mul] using h
  have hsym : K j k = K k j := by
    simpa only [star_trivial] using hK.isHermitian.apply k j
  change K i j = K i k / s * (K j k / s)
  rw [hsym, ← he k, ← hs2, ← he i]
  field_simp [hs]
  ring

private def scalarCoordinates {d : ℕ} (u : Fin d → Fin 1 → ℂ) :
    RealGramIndex d → ℝ
  | .inl i => (u i 0).re
  | .inr i => (u i 0).im

private theorem realGram_singleColumn_eq_outerSquare {d : ℕ} (u : Fin d → Fin 1 → ℂ) :
    realGram u = Matrix.vecMulVec (scalarCoordinates u) (scalarCoordinates u) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [realGram, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Fin.sum_univ_one, Matrix.vecMulVec] <;> rfl

theorem realGram_rank_singleColumn_le_one {d : ℕ} (u : Fin d → Fin 1 → ℂ) :
    (realGram u).rank ≤ 1 := by
  rw [realGram_singleColumn_eq_outerSquare, Matrix.vecMulVec_eq (Fin 1)]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using
    (Matrix.rank_le_card_width (Matrix.replicateCol (Fin 1) (scalarCoordinates u))))

theorem exists_singleColumn_realGram_of_rank_le_one {d : ℕ}
    {K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ} (hK : K.PosSemidef)
    (hr : K.rank ≤ 1) : ∃ u : Fin d → Fin 1 → ℂ, realGram u = K := by
  obtain ⟨x, rfl⟩ := exists_outerSquare_of_posSemidef_rank_le_one hK hr
  let u (i : Fin d) (_ : Fin 1) : ℂ := ⟨x (.inl i), x (.inr i)⟩
  refine ⟨u, ?_⟩
  rw [realGram_singleColumn_eq_outerSquare]
  have hx : scalarCoordinates u = x := by
    funext i
    cases i <;> rfl
  rw [hx]

noncomputable def rankOneRealGramNorm {d : ℕ} (A : Fin d → Fin d → ℂ) : ℝ≥0∞ :=
  sSup {r | ∃ K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ,
    IsQuadraticGram K ∧ K.rank ≤ 1 ∧ r = ENNReal.ofReal (realGramScore A K)}

private theorem exists_rotated_singleColumn {d : ℕ} (A : Fin d → Fin d → ℂ)
    (u : Fin d → Fin 1 → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    ∃ v : Fin d → Fin 1 → ℂ, (∀ i, ∑ k, ‖v i k‖ ^ 2 ≤ 1) ∧
      realGramScore A (realGram v) = ‖quadraticPairing A u‖ := by
  obtain ⟨r, hr, hz⟩ := exists_square_phase (quadraticPairing A u)
  refine ⟨fun i k => r * u i k, fun i => by simpa [norm_mul, hr] using hu i, ?_⟩
  rwa [realGramScore_eq_re_pairing, quadraticPairing_rotate]

/-- The rank-at-most-one Gram supremum is the scalar polynomial norm. -/
theorem rankOneRealGramNorm_eq_polydiskNorm {d : ℕ} (A : Fin d → Fin d → ℂ) :
    rankOneRealGramNorm A = polydiskNorm (quadraticPolynomial A) := by
  rw [← singleColumnPairingNorm_eq_polydiskNorm]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨K, hK, hr, rfl⟩
    obtain ⟨u, rfl⟩ := exists_singleColumn_realGram_of_rank_le_one hK.1 hr
    have hu (i : Fin d) := (realGram_diagonal u i).symm.trans_le (hK.2 i)
    rw [realGramScore_eq_re_pairing]
    exact (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans <|
      le_sSup ⟨u, hu, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hscore⟩ := exists_rotated_singleColumn A u hu
    have hK : IsQuadraticGram (realGram v) :=
      ⟨realGram_posSemidef v, fun i => (realGram_diagonal v i).trans_le (hv i)⟩
    exact le_sSup ⟨realGram v, hK, realGram_rank_singleColumn_le_one v,
      congrArg ENNReal.ofReal hscore.symm⟩

/-- A rank-at-most-one feasible real Gram attains the scalar norm. -/
theorem exists_rankOneRealGram_maximizer {d : ℕ} (A : Fin d → Fin d → ℂ) :
    ∃ K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ,
      IsQuadraticGram K ∧ K.rank ≤ 1 ∧
        rankOneRealGramNorm A = ENNReal.ofReal (realGramScore A K) := by
  obtain ⟨w, hw⟩ := exists_torus_norming_point (quadraticPolynomial A)
  let u (i : Fin d) (_ : Fin 1) := w.val i
  have hu (i : Fin d) : ∑ k, ‖u i k‖ ^ 2 ≤ 1 := by
    rw [Fin.sum_univ_one]
    simp [u, w.property i]
  obtain ⟨v, hv, hscore⟩ := exists_rotated_singleColumn A u hu
  have hK : IsQuadraticGram (realGram v) :=
    ⟨realGram_posSemidef v, fun i => (realGram_diagonal v i).trans_le (hv i)⟩
  refine ⟨realGram v, hK, realGram_rank_singleColumn_le_one v, ?_⟩
  rw [rankOneRealGramNorm_eq_polydiskNorm, polydiskNorm_eq_torusNorm, hw, hscore]
  rw [← eval_eq_singleColumnPairing]

end Tridisk
