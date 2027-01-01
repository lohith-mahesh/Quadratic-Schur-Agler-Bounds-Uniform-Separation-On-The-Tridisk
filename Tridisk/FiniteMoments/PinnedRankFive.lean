import Tridisk.FiniteMoments.PinnedMaximum
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection

/-!
# Rank compression for the degree-two pinned test

Projection onto the span of the constant, the degree-one vectors, and the
polynomial moment vector preserves the objective and decreases the shifted
energies. Thus a maximizing pinned Gram has rank at most `d + 2`.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder ENNReal InnerProductSpace

private theorem degree_le_one_cases {d : ℕ} {a : Exponent d} (ha : degree a ≤ 1) :
    a = 0 ∨ ∃ i, a = coordinate i := by
  classical
  by_cases hz : a = 0
  · exact Or.inl hz
  · right
    have hi : ∃ i, 0 < a i := by
      by_contra h
      exact hz (funext fun i => Nat.eq_zero_of_le_zero
        (Nat.le_of_not_gt (fun hpos => h ⟨i, hpos⟩)))
    obtain ⟨i, hi⟩ := hi
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      have hs : a i ≤ degree a :=
        Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
      simpa [coordinate] using (Nat.le_antisymm (hs.trans ha) hi)
    · have hs : a j + a i ≤ degree a := by
        have hsub : ({j, i} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        simpa [degree, Finset.sum_pair hji] using
          (Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub
            (fun k _ _ => Nat.zero_le (a k)))
      have hj : a j = 0 := by omega
      simp [coordinate, hji, hj]

/-- For every pinned Gram at cutoff two, orthogonal compression to at most
`d + 2` dimensions preserves the chosen coefficient energy. -/
theorem exists_pinnedGram_rank_le_of_preserves_energy {d : ℕ} {G : Gram d 2}
    (hG : IsPinnedGram G) (p : Polynomial d) :
    ∃ H : Gram d 2, IsPinnedGram H ∧ H.rank ≤ d + 2 ∧
      gramEnergy H (polynomialVector 2 p) = gramEnergy G (polynomialVector 2 p) := by
  classical
  let v₀ := pinnedBasis hG
  let R : Vectors d 2 →ₗ[ℂ] GramHilbert hG.posSemidef := (gramKernel G).mkQ
  let gens : Option (Option (Fin d)) → GramHilbert hG.posSemidef
    | none => pinnedMomentVector hG p
    | some none => pinnedUnit hG
    | some (some i) => v₀ ⟨coordinate i, by simp⟩
  let P := Submodule.span ℂ (Set.range gens)
  letI : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ (Set.finite_range gens)
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  let proj := P.orthogonalProjection
  let v (a : DegreeBall d 2) : P := proj (v₀ a)
  let H : Gram d 2 := fun a b => ⟪v a, v b⟫_ℂ
  have hlow (a : DegreeBall d 2) (ha : degree a.val ≤ 1) : v₀ a ∈ P := by
    apply Submodule.subset_span
    rcases degree_le_one_cases ha with h0 | ⟨i, hi⟩
    · have h : a = constantIndex d 2 := Subtype.ext h0
      subst a
      exact ⟨some none, rfl⟩
    · have h : a = (⟨coordinate i, by simp⟩ : DegreeBall d 2) := Subtype.ext hi
      subst a
      exact ⟨some (some i), rfl⟩
  have hsum (u : Vectors d 2) : (∑ a, u a • v₀ a) = R u := by
    conv_rhs => rw [← sum_coefficient_singles u]
    simp only [map_sum, map_smul, Pi.basisFun_apply, v₀, R, pinnedBasis]
    rfl
  have hform (u : Vectors d 2) :
      star u ⬝ᵥ H *ᵥ u = ⟪proj (R u), proj (R u)⟫_ℂ := by
    have hs : (∑ a, u a • v a) = proj (R u) := by
      rw [← hsum u, map_sum]
      simp only [map_smul, v]
    rw [← hs]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      dotProduct, Matrix.mulVec, H, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have henergy (u : Vectors d 2) : gramEnergy H u = ‖proj (R u)‖ ^ 2 := by
    unfold gramEnergy
    rw [hform]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (proj (R u))).symm
  have hsource (u : Vectors d 2) : gramEnergy G u = ‖(R u : GramHilbert hG.posSemidef)‖ ^ 2 := by
    rw [gramHilbert_norm_sq, show R u = Submodule.Quotient.mk u from rfl, quotientEnergy_mk]
  have hfixed (u : GramHilbert hG.posSemidef) (hu : u ∈ P) : ‖proj u‖ = ‖u‖ := by
    calc
      ‖proj u‖ = ‖((proj u : P) : GramHilbert hG.posSemidef)‖ := rfl
      _ = ‖u‖ := congrArg norm ((P.orthogonalProjection_eq_self_iff).mpr hu)
  have hunit : v₀ (constantIndex d 2) ∈ P := hlow _ (by simp [constantIndex])
  have hproj_norm (u : GramHilbert hG.posSemidef) : ‖proj u‖ ≤ ‖u‖ :=
    (proj.le_opNorm u).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right P.orthogonalProjection_norm_le (norm_nonneg u))
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨Matrix.IsHermitian.ext fun a b => inner_conj_symm (𝕜 := ℂ) (v a) (v b), fun u => ?_⟩
    rw [hform, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
    positivity
  · have hv : ‖v (constantIndex d 2)‖ = 1 := by
      change ‖proj (v₀ (constantIndex d 2))‖ = 1
      exact (hfixed _ hunit).trans (pinnedUnit_norm hG)
    change ⟪v (constantIndex d 2), v (constantIndex d 2)⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num
  · intro i u hu
    rw [henergy, henergy]
    have hmem : R u ∈ P := by
      rw [← hsum u]
      apply Submodule.sum_mem
      intro a _
      by_cases h : degree a.val ≤ 1
      · exact Submodule.smul_mem _ _ (hlow a h)
      · rw [hu a (by omega), zero_smul]
        exact Submodule.zero_mem _
    rw [hfixed _ hmem]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hproj_norm _) 2).trans ?_
    rw [← hsource, ← hsource]
    exact hG.shiftEnergy i u hu
  · let b := stdOrthonormalBasis ℂ P
    let A : Matrix (DegreeBall d 2) (Fin (Module.finrank ℂ P)) ℂ :=
      fun i k => ⟪v i, b k⟫_ℂ
    let B : Matrix (Fin (Module.finrank ℂ P)) (DegreeBall d 2) ℂ :=
      fun k j => ⟪b k, v j⟫_ℂ
    have hAB : A * B = H := by
      ext i j
      exact b.sum_inner_mul_inner (v i) (v j)
    have hdim : Module.finrank ℂ P ≤ d + 2 := by
      change Module.finrank ℂ (Submodule.span ℂ (Set.range gens)) ≤ d + 2
      calc
        _ ≤ (Set.range gens).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Option (Option (Fin d))) := by
          rw [Set.toFinset_card]
          exact Fintype.card_range_le gens
        _ = d + 2 := by simp [Nat.add_assoc]
    rw [← hAB]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width A).trans (by simpa using hdim))
  · rw [henergy, hsource]
    have hmem : R (polynomialVector 2 p) ∈ P :=
      Submodule.subset_span ⟨none, rfl⟩
    rw [hfixed _ hmem]

/-- The degree-two pinned maximum has an optimal Gram of rank at most `d + 2`. -/
theorem exists_rankBound_pinnedGram_maximizer {d : ℕ} (p : Polynomial d) :
    ∃ H : Gram d 2, IsPinnedGram H ∧ H.rank ≤ d + 2 ∧
      pinnedNorm 2 p = ENNReal.ofReal (Real.sqrt (gramEnergy H (polynomialVector 2 p))) := by
  obtain ⟨G, hG, hg⟩ := pinnedNorm_attains 2 p
  obtain ⟨H, hh, hr, he⟩ := exists_pinnedGram_rank_le_of_preserves_energy hG p
  refine ⟨H, hh, hr, ?_⟩
  rw [hg, he, ← pinnedMomentVector_norm_sq hG p, Real.sqrt_sq (norm_nonneg _)]

/-- In particular, a tridisk quadratic has a rank-at-most-five pinned optimum. -/
theorem exists_rankFive_pinnedGram_maximizer (p : Polynomial 3) :
    ∃ H : Gram 3 2, IsPinnedGram H ∧ H.rank ≤ 5 ∧
      pinnedNorm 2 p = ENNReal.ofReal (Real.sqrt (gramEnergy H (polynomialVector 2 p))) :=
  exists_rankBound_pinnedGram_maximizer p

end Tridisk.FiniteMoments
