import Tridisk.Foundations.ExtremeGramRank
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A compact convex family of real Gram pairs. At an extreme pair,
the two rank-perturbation dimensions together are at most three. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix

abbrev RealGram (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def GramPairs (d : ℕ) : Set (RealGram d × RealGram d) :=
  {K | K.1.PosSemidef ∧ K.2.PosSemidef ∧ ∀ i, K.1 i i + K.2 i i ≤ 1}

private theorem psd_smul {d : ℕ} {A : RealGram d} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : (t • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul]
    rw [show A j i = A i j from congrFun (congrFun hA.1 i) j]
  · rw [smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg ht (hA.2 x)

private theorem shrink_perturbation {d : ℕ} {t s : ℝ} {D : RealGram d}
    (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hD : ((1 : RealGram d) + t • D).PosSemidef) :
    ((1 : RealGram d) + s • D).PosSemidef := by
  have he : (1 - s/t) • (1 : RealGram d) + (s/t) • (1 + t • D) = 1 + s • D := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [ht.ne']
    ring
  rw [← he]
  exact (psd_smul Matrix.PosSemidef.one (sub_nonneg.mpr ((div_le_one₀ ht).mpr hst))).add
    (psd_smul hD (div_nonneg hs ht.le))

private theorem common_perturbation {d e : ℕ} {D : RealGram d} {E : RealGram e}
    (hD : D.IsHermitian) (hE : E.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ((1 : RealGram d) + t • D).PosSemidef ∧
      ((1 : RealGram d) - t • D).PosSemidef ∧
      ((1 : RealGram e) + t • E).PosSemidef ∧ ((1 : RealGram e) - t • E).PosSemidef := by
  obtain ⟨a, ha, hDa, hDam⟩ := exists_posSemidef_identity_perturbations hD
  obtain ⟨b, hb, hEb, hEbm⟩ := exists_posSemidef_identity_perturbations hE
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  exact ⟨t, ht, shrink_perturbation ha ht.le (min_le_left _ _) hDa,
    by simpa only [smul_neg, ← sub_eq_add_neg] using
      shrink_perturbation ha ht.le (min_le_left _ _) (D := -D) (by simpa [sub_eq_add_neg] using hDam),
    shrink_perturbation hb ht.le (min_le_right _ _) hEb,
    by simpa only [smul_neg, ← sub_eq_add_neg] using
      shrink_perturbation hb ht.le (min_le_right _ _) (D := -E) (by simpa [sub_eq_add_neg] using hEbm)⟩

private def pairLoads {d r s : ℕ} (F : Matrix (Fin d) (Fin r) ℝ) (G : Matrix (Fin d) (Fin s) ℝ) :
    (RealGram r × RealGram s) →ₗ[ℝ] (Fin d → ℝ) where
  toFun D i := (F * D.1 * Fᴴ) i i + (G * D.2 * Gᴴ) i i
  map_add' D E := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Pi.add_apply]
    ring
  map_smul' a D := by
    ext i
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, mul_add]

private theorem factor_sandwich_injective {d r : ℕ}
    {F : Matrix (Fin d) (Fin r) ℝ} {G : Matrix (Fin r) (Fin d) ℝ}
    (h : G * F = 1) : Function.Injective (fun D : RealGram r => F * D * Fᴴ) := by
  intro D E he
  have hh : Fᴴ * Gᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one]
  have hD (M : RealGram r) : G * (F * M * Fᴴ) * Gᴴ = M := by
    simp only [← Matrix.mul_assoc, h, Matrix.one_mul]
    rw [Matrix.mul_assoc M, hh, Matrix.mul_one]
  change F * D * Fᴴ = F * E * Fᴴ at he
  rw [← hD D, he, hD E]

theorem extremeGramPairs_rank {d : ℕ} {K : RealGram d × RealGram d}
    (hK : K ∈ (GramPairs d).extremePoints ℝ) :
    K.1.rank * (K.1.rank + 1) / 2 + K.2.rank * (K.2.rank + 1) / 2 ≤ d := by
  obtain ⟨F, L, hF, hL⟩ := exists_fullColumnFactor_of_posSemidef hK.1.1
  obtain ⟨G, M, hG, hM⟩ := exists_fullColumnFactor_of_posSemidef hK.1.2.1
  by_contra! hbad
  obtain ⟨D, E, hne, hD, hE, hload⟩ := exists_paired_hermitian_perturbation (pairLoads F G) hbad
  obtain ⟨t, ht, hDp, hDm, hEp, hEm⟩ := common_perturbation hD hE
  let Δ : RealGram d × RealGram d := (F * D * Fᴴ, G * E * Gᴴ)
  have hΔ : Δ ≠ 0 := by
    intro h
    apply hne
    apply Prod.ext
    · apply factor_sandwich_injective hL
      simpa [Δ] using congrArg Prod.fst h
    · apply factor_sandwich_injective hM
      simpa [Δ] using congrArg Prod.snd h
  have hload' (i : Fin d) : Δ.1 i i + Δ.2 i i = 0 := congrFun hload i
  have hplus : K + t • Δ ∈ GramPairs d := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · rw [show (K + t • Δ).1 = F * (1 + t • D) * Fᴴ by
        simp [Δ, hF, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
      exact hDp.mul_mul_conjTranspose_same F
    · rw [show (K + t • Δ).2 = G * (1 + t • E) * Gᴴ by
        simp [Δ, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
      exact hEp.mul_mul_conjTranspose_same G
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [hK.1.2.2 i, congrArg (t * ·) (hload' i)]
  have hminus : K - t • Δ ∈ GramPairs d := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · rw [show (K - t • Δ).1 = F * (1 - t • D) * Fᴴ by
        simp [Δ, hF, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
      exact hDm.mul_mul_conjTranspose_same F
    · rw [show (K - t • Δ).2 = G * (1 - t • E) * Gᴴ by
        simp [Δ, hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
      exact hEm.mul_mul_conjTranspose_same G
    · simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [hK.1.2.2 i, congrArg (t * ·) (hload' i)]
  have hseg : K ∈ openSegment ℝ (K + t • Δ) (K - t • Δ) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he := (hK.2 hplus hminus hseg).1
  have hz : t • Δ = 0 := add_left_cancel (he.trans (add_zero K).symm)
  exact hΔ ((smul_eq_zero.mp hz).resolve_left ht.ne')


private theorem continuous_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun K : RealGram d => K i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem psd_isClosed (d : ℕ) : IsClosed {A : RealGram d | A.PosSemidef} := by
  let s : Set (RealGram d) := ⋂ i, ⋂ j, {A | A j i = A i j}
  let t : Set (RealGram d) := ⋂ x : Fin d → ℝ, {A | 0 ≤ dotProduct (star x) (A *ᵥ x)}
  have hs : IsClosed s := isClosed_iInter (fun i =>
    isClosed_iInter (fun j => isClosed_eq (continuous_entry j i) (continuous_entry i j)))
  have ht : IsClosed t := by
    apply isClosed_iInter
    intro x
    apply isClosed_le continuous_const
    unfold dotProduct Matrix.mulVec
    refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
    exact continuous_finset_sum _ fun j _ => (continuous_entry i j).mul continuous_const
  have he : {A : RealGram d | A.PosSemidef} = s ∩ t := by
    ext A
    simp only [s, t, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Matrix.PosSemidef,
      Matrix.IsHermitian, Matrix.ext_iff, Matrix.conjTranspose_apply, star_trivial]
    have hc : Aᴴ = fun i j => A j i := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hc]
  rw [he]
  exact hs.inter ht

theorem gramPairs_isClosed (d : ℕ) : IsClosed (GramPairs d) := by
  let loads : Set (RealGram d × RealGram d) :=
    ⋂ i : Fin d, {K | K.1 i i + K.2 i i ≤ 1}
  have hl : IsClosed loads := isClosed_iInter fun i =>
    isClosed_le (((continuous_entry i i).comp continuous_fst).add
      ((continuous_entry i i).comp continuous_snd)) continuous_const
  convert ((psd_isClosed d).prod (psd_isClosed d)).inter hl using 1
  ext K
  simp [GramPairs, loads, and_assoc]

private theorem psd_diag_nonneg {d : ℕ} {A : RealGram d} (hA : A.PosSemidef)
    (i : Fin d) : 0 ≤ A i i := by
  simpa [dotProduct, Matrix.mulVec, Finsupp.single_apply, Pi.single_apply] using
    hA.2 (Pi.single i 1)

private theorem psd_entry_mem_Icc {d : ℕ} {A : RealGram d} (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i ≤ 1) (i j : Fin d) : A i j ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨F, _, hf, _⟩ := exists_fullColumnFactor_of_posSemidef hA
  have hentry (i j : Fin d) : A i j = ∑ k, F i k * F j k := by
    conv_lhs => rw [hf]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsq (i : Fin d) : A i i = ∑ k, (F i k)^2 := by
    simp [hentry, pow_two]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (F i) (F j)
  rw [← hentry, ← hsq, ← hsq] at hcs
  have hp : A i i * A j j ≤ 1 := by
    exact mul_le_one₀ (hdiag i) (psd_diag_nonneg hA j) (hdiag j)
  exact abs_le.mp (by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact hcs.trans hp)

theorem gramPairs_isCompact (d : ℕ) : IsCompact (GramPairs d) := by
  let box : Set (RealGram d) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1))
  have hb : IsCompact box := isCompact_univ_pi (fun _ =>
    isCompact_univ_pi (fun _ => isCompact_Icc))
  refine (hb.prod hb).of_isClosed_subset (gramPairs_isClosed d) ?_
  intro K hK
  have hK' : K.1.PosSemidef ∧ K.2.PosSemidef ∧ ∀ i, K.1 i i + K.2 i i ≤ 1 := hK
  simp only [box, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun i j => psd_entry_mem_Icc hK'.1 (fun k => by
      linarith only [hK'.2.2 k, psd_diag_nonneg hK'.2.1 k]) i j,
    fun i j => psd_entry_mem_Icc hK'.2.1 (fun k => by
      linarith only [hK'.2.2 k, psd_diag_nonneg hK'.1 k]) i j⟩

theorem gramPairs_convex (d : ℕ) : Convex ℝ (GramPairs d) := by
  intro X hX Y hY a b ha hb hab
  have hX' : X.1.PosSemidef ∧ X.2.PosSemidef ∧ ∀ i, X.1 i i + X.2 i i ≤ 1 := hX
  have hY' : Y.1.PosSemidef ∧ Y.2.PosSemidef ∧ ∀ i, Y.1 i i + Y.2 i i ≤ 1 := hY
  refine ⟨(psd_smul hX'.1 ha).add (psd_smul hY'.1 hb),
    (psd_smul hX'.2.1 ha).add (psd_smul hY'.2.1 hb), fun i => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (hX'.2.2 i) ha,
    mul_le_mul_of_nonneg_left (hY'.2.2 i) hb, hab]

/-- At an extreme feasible tridisk pair, either one block vanishes or both
blocks have rank at most one. -/
theorem extremeGramPairs_cases {K : RealGram 3 × RealGram 3} (hK : K ∈ (GramPairs 3).extremePoints ℝ) :
    K.1.rank = 0 ∨ K.2.rank = 0 ∨ (K.1.rank = 1 ∧ K.2.rank = 1) := by
  have h := extremeGramPairs_rank hK
  by_cases hp : K.1.rank = 0
  · exact Or.inl hp
  by_cases hq : K.2.rank = 0
  · exact Or.inr (Or.inl hq)
  apply Or.inr ∘ Or.inr
  constructor <;> by_contra! hn
  · have h₁ : 2*3 ≤ K.1.rank*(K.1.rank+1) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : 1*2 ≤ K.2.rank*(K.2.rank+1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have h₁ : 1*2 ≤ K.1.rank*(K.1.rank+1) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : 2*3 ≤ K.2.rank*(K.2.rank+1) := Nat.mul_le_mul (by omega) (by omega)
    omega

end Tridisk.RealGraded
