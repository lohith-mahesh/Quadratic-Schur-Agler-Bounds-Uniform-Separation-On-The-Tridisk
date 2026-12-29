import Tridisk.Foundations.RealGramDuality
import Tridisk.Foundations.RealGramFactorRank
import Tridisk.Foundations.SymmetricPerturbation
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! Rank of an extreme optimal Gram and the resulting small operator witness. -/

namespace Tridisk

open scoped Matrix ENNReal

private abbrev Gram (d : ℕ) := Matrix (RealGramIndex d) (RealGramIndex d) ℝ

private def perturbedLoads {d r : ℕ} (F : Matrix (RealGramIndex d) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Fin d → ℝ) where
  toFun D i := (F * D * Fᴴ) (.inl i) (.inl i) + (F * D * Fᴴ) (.inr i) (.inr i)
  map_add' D E := by
    ext i
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' a D := by
    ext i
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, mul_add]

private theorem exists_extreme_optimalGram {d : ℕ} (A : Fin d → Fin d → ℂ) :
    ∃ K : Gram d, K ∈ Set.extremePoints ℝ {K : Gram d | IsQuadraticGram K} ∧
      ∀ L : Gram d, IsQuadraticGram L → realGramScore A L ≤ realGramScore A K := by
  obtain ⟨J, hJ, hmax⟩ := exists_quadraticGram_maximizer A
  let m := realGramScore A J
  let S : Set (Gram d) := {K | IsQuadraticGram K} ∩ {K | realGramScore A K = m}
  have hc : IsCompact S := (isCompact_quadraticGrams d).inter_right
    (isClosed_eq (continuous_realGramScore A) continuous_const)
  letI : NormedAddCommGroup (Gram d) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Gram d) := Matrix.normedSpace
  obtain ⟨K, hK⟩ := hc.extremePoints_nonempty ⟨J, hJ, rfl⟩
  have hKm : realGramScore A K = m := hK.1.2
  refine ⟨K, mem_extremePoints.mpr ⟨hK.1.1, ?_⟩, fun L hL => hKm ▸ hmax L hL⟩
  intro L hL M hM hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hm := congrArg (realGramScore A) heq
  rw [realGramScore_add, realGramScore_smul, realGramScore_smul, hKm] at hm
  have hLm := hmax L hL
  have hMm := hmax M hM
  have htot : a * (m - realGramScore A L) + b * (m - realGramScore A M) = 0 := by
    have haux := congrArg (fun x : ℝ => x * m) hab
    dsimp at haux
    linarith only [hm, haux, show
      a * (m - realGramScore A L) + b * (m - realGramScore A M) =
        (a + b) * m - (a * realGramScore A L + b * realGramScore A M) by ring]
  have hnL := mul_nonneg ha.le (sub_nonneg.mpr hLm)
  have hnM := mul_nonneg hb.le (sub_nonneg.mpr hMm)
  have heL : realGramScore A L = m := (sub_eq_zero.mp
    ((mul_eq_zero.mp (show a * (m - realGramScore A L) = 0 by linarith)).resolve_left ha.ne')).symm
  have heM : realGramScore A M = m := (sub_eq_zero.mp
    ((mul_eq_zero.mp (show b * (m - realGramScore A M) = 0 by linarith)).resolve_left hb.ne')).symm
  exact hK.2 (show L ∈ S from ⟨hL, heL⟩) (show M ∈ S from ⟨hM, heM⟩)
    ⟨a, b, ha, hb, hab, heq⟩

theorem rank_bound_of_extreme_quadraticGram {d : ℕ} {K : Gram d}
    (hK : K ∈ Set.extremePoints ℝ {K : Gram d | IsQuadraticGram K}) :
    K.rank * (K.rank + 1) / 2 ≤ d := by
  obtain ⟨F, G, hF, hG⟩ := exists_fullColumnFactor_of_posSemidef hK.1.1
  by_contra! hbad
  obtain ⟨D, hDne, hD, hload⟩ := exists_hermitian_perturbation (perturbedLoads F) hbad
  obtain ⟨t, ht, hp, hm⟩ := exists_posSemidef_identity_perturbations hD
  let Δ := F * D * Fᴴ
  have hΔ : Δ ≠ 0 := by
    intro h0
    apply hDne
    have hGh : Fᴴ * Gᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hG, Matrix.conjTranspose_one]
    have he : G * Δ * Gᴴ = D := by
      simp only [Δ, ← Matrix.mul_assoc, hG, Matrix.one_mul]
      rw [Matrix.mul_assoc D, hGh, Matrix.mul_one]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at he
    exact he.symm
  have hLoads (i : Fin d) : Δ (.inl i) (.inl i) + Δ (.inr i) (.inr i) = 0 :=
    congrFun hload i
  have hpEq : F * (1 + t • D) * Fᴴ = K + t • Δ := by
    simp only [Δ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← hF]
  have hmEq : F * (1 - t • D) * Fᴴ = K - t • Δ := by
    simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← hF]
  have hpK : IsQuadraticGram (K + t • Δ) := by
    refine ⟨hpEq ▸ hp.mul_mul_conjTranspose_same F, fun i => ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hK.1.2 i, congrArg (fun x : ℝ => t * x) (hLoads i)]
  have hmK : IsQuadraticGram (K - t • Δ) := by
    refine ⟨hmEq ▸ hm.mul_mul_conjTranspose_same F, fun i => ?_⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hK.1.2 i, congrArg (fun x : ℝ => t * x) (hLoads i)]
  have hseg : K ∈ openSegment ℝ (K + t • Δ) (K - t • Δ) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have he := (hK.2 hpK hmK hseg).1
  have hzero : t • Δ = 0 := add_left_cancel (he.trans (add_zero K).symm)
  exact hΔ ((smul_eq_zero.mp hzero).resolve_left ht.ne')

/-- Some real Gram maximizer has rank satisfying the triangular rank bound. -/
theorem exists_rankBound_quadraticGram_maximizer {d : ℕ} (A : Fin d → Fin d → ℂ) :
    ∃ K : Gram d, IsQuadraticGram K ∧ K.rank * (K.rank + 1) / 2 ≤ d ∧
      schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal (realGramScore A K) := by
  obtain ⟨K, hK, hmax⟩ := exists_extreme_optimalGram A
  refine ⟨K, hK.1, rank_bound_of_extreme_quadraticGram hK, ?_⟩
  rw [schurAglerNorm_realGramProgram]
  refine le_antisymm (sSup_le ?_) (realGramScore_le_realGramNorm A K hK.1)
  rintro _ ⟨L, hL, rfl⟩
  exact ENNReal.ofReal_le_ofReal (hmax L hL)

/-- In at most four variables, the bilinear optimum is attained by
columns with at most two complex entries. -/
theorem exists_small_quadratic_maximizingPairing {d : ℕ} (hd : d ≤ 4)
    (A : Fin d → Fin d → ℂ) :
    ∃ r ≤ 2, ∃ u : Fin d → Fin r → ℂ, (∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) ∧
      schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal ‖quadraticPairing A u‖ := by
  obtain ⟨K, hK, hr, hnorm⟩ := exists_rankBound_quadraticGram_maximizer A
  obtain ⟨F, _, hF, _⟩ := exists_fullColumnFactor_of_posSemidef hK.1
  let u (i : Fin d) (k : Fin K.rank) : ℂ := ⟨F (.inl i) k, F (.inr i) k⟩
  have hGram : realGram u = K := by
    conv_rhs => rw [hF]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [realGram, Matrix.mul_apply, Matrix.conjTranspose_apply, u] <;> rfl
  have hu (i : Fin d) : ∑ k, ‖u i k‖ ^ 2 ≤ 1 := by
    rw [← realGram_diagonal, hGram]
    exact hK.2 i
  have hsize : K.rank ≤ 2 := by
    by_contra h
    have h₃ : 3 ≤ K.rank := by omega
    have hp : 3 * 4 ≤ K.rank * (K.rank + 1) :=
      Nat.mul_le_mul h₃ (Nat.succ_le_succ h₃)
    omega
  refine ⟨K.rank, hsize, u, hu, ?_⟩
  apply le_antisymm ?_ (quadraticPairing_le_schurAglerNorm A u hu)
  rw [hnorm]
  conv_lhs => rw [← hGram, realGramScore_eq_re_pairing]
  exact ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)

/-- For at most four variables, dimension at most four attains the quadratic
Schur–Agler norm. The actual constructed tuple has a middle grade of size at most two. -/
theorem exists_small_quadratic_maximizingTuple {d : ℕ} (hd : d ≤ 4)
    (A : Fin d → Fin d → ℂ) :
    ∃ r ≤ 2, ∃ T : ContractionTuple d (ThreeGradeSpace (Fin r)),
      schurAglerNorm (quadraticPolynomial A) =
        ENNReal.ofReal ‖evaluate (quadraticPolynomial A) T‖ := by
  obtain ⟨r, hr, u, hu, hnorm⟩ := exists_small_quadratic_maximizingPairing hd A
  refine ⟨r, hr, varopoulosTuple u hu, ?_⟩
  rw [norm_evaluate_quadraticPolynomial_varopoulosTuple]
  exact hnorm

end Tridisk
