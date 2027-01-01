import Tridisk.Foundations.BidiskIsometricDilation
import Tridisk.Foundations.CommutingIsometryOperatorBounds
import Tridisk.Foundations.HilbertPairOperators

/-! The two-by-two form of Andô's inequality used in the pinned slice
factorization. Matrix evaluation is assembled from scalar evaluations. -/

namespace Tridisk

open scoped InnerProductSpace

noncomputable section

private theorem pair_eq_of_coords {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : HilbertPair E} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective (Prod.ext h₁ h₂)

private theorem pair_sum_fst {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (f : ι → HilbertPair E) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (hilbertFirst : HilbertPair E →L[ℂ] E) _ _

private theorem pair_sum_snd {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (f : ι → HilbertPair E) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum ((ContinuousLinearMap.snd ℂ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap) _ _

private theorem pair_smul_fst {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x : HilbertPair E) : (c • x).fst = c • x.fst := rfl

private theorem pair_smul_snd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x : HilbertPair E) : (c • x).snd = c • x.snd := rfl

private theorem eval_sum_of_support_subset (p : Polynomial 2) (s : Finset (Fin 2 →₀ ℕ))
    (h : p.support ⊆ s) (z w : ℂ) :
    MvPolynomial.eval ![z, w] p = ∑ m ∈ s, (z ^ m 0 * w ^ m 1) * p.coeff m := by
  classical
  rw [MvPolynomial.eval_eq']
  trans ∑ m ∈ p.support, (z ^ m 0 * w ^ m 1) * p.coeff m
  · simp [Fin.prod_univ_two, mul_comm]
  · apply Finset.sum_subset h
    intro m _ hm
    have hc : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [hc]

private theorem evaluate_sum_of_support_subset {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (p : Polynomial 2) (s : Finset (Fin 2 →₀ ℕ))
    (h : p.support ⊆ s) (T : ContractionTuple 2 E) :
    evaluate p T = ∑ m ∈ s, p.coeff m • (T.operator 0 ^ m 0 * T.operator 1 ^ m 1) := by
  classical
  simp only [evaluate, MvPolynomial.sum_def, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  apply Finset.sum_subset h
  intro m _ hm
  have hc : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
  simp [hc]

private theorem norm_bidisk_pair_evaluate_isometries {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : ContractionTuple 2 E)
    (hT : ∀ k x, ‖T.operator k x‖ = ‖x‖)
    (a b c d : Polynomial 2) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ u v : ℂ,
      ‖MvPolynomial.eval ![z, w] a * u + MvPolynomial.eval ![z, w] b * v‖ ^ 2 +
        ‖MvPolynomial.eval ![z, w] c * u + MvPolynomial.eval ![z, w] d * v‖ ^ 2 ≤
        K ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    ‖hilbertPairBlock (evaluate a T) (evaluate b T) (evaluate c T) (evaluate d T)‖ ≤ K := by
  classical
  let s := a.support ∪ b.support ∪ c.support ∪ d.support
  have hs₁ : a.support ⊆ s := (Finset.subset_union_left.trans Finset.subset_union_left).trans
    Finset.subset_union_left
  have hs₂ : b.support ⊆ s := (Finset.subset_union_right.trans Finset.subset_union_left).trans
    Finset.subset_union_left
  have hs₃ : c.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hs₄ : d.support ⊆ s := Finset.subset_union_right
  let P := hilbertPairMap (T.operator 0)
  let Q := hilbertPairMap (T.operator 1)
  let M (m : Fin 2 →₀ ℕ) : Operator (HilbertPair E) :=
    hilbertPairScalarBlock (a.coeff m) (b.coeff m) (c.coeff m) (d.coeff m)
  have hp : star P * P = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
      (norm_hilbertPairMap_apply_of_isometry _ (hT 0))
  have hq : star Q * Q = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
      (norm_hilbertPairMap_apply_of_isometry _ (hT 1))
  have hcomm (u : ℂ) (X : Operator E) : Commute (u • (1 : Operator E)) X := by
    change (u • (1 : Operator E)) * X = X * (u • (1 : Operator E))
    simp [smul_mul_assoc, mul_smul_comm]
  have hc (j : Fin 2) (m : Fin 2 →₀ ℕ) : Commute (M m) (hilbertPairMap (T.operator j)) :=
    hilbertPairBlock_mul_pairMap _ _ _ _ _ (hcomm _ _) (hcomm _ _) (hcomm _ _) (hcomm _ _)
  have heq :
      hilbertPairBlock (evaluate a T) (evaluate b T) (evaluate c T) (evaluate d T) =
        ∑ m ∈ s, (P ^ m 0 * Q ^ m 1) * M m := by
    ext x
    apply pair_eq_of_coords
    · simp only [pair_sum_fst, pair_sum_snd, pair_smul_fst, pair_smul_snd, hilbertPairBlock_fst,
        evaluate_sum_of_support_subset a s hs₁ T, evaluate_sum_of_support_subset b s hs₂ T,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
        P, Q, hilbertPairMap_pow_apply_fst, M, hilbertPairScalarBlock_fst, map_add, map_smul,
        Finset.sum_add_distrib]
      try rfl
    · simp only [pair_sum_fst, pair_sum_snd, pair_smul_fst, pair_smul_snd, hilbertPairBlock_snd,
        evaluate_sum_of_support_subset c s hs₃ T, evaluate_sum_of_support_subset d s hs₄ T,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
        P, Q, hilbertPairMap_pow_apply_snd, M, hilbertPairScalarBlock_snd, map_add, map_smul,
        Finset.sum_add_distrib]
      try rfl
  rw [heq]
  apply norm_operator_sum_le_of_commuting_isometries P Q hp hq
    (hilbertPairMap_commute _ _ (T.commutes 0 1)) s M (fun m => m 0) (fun m => m 1)
    (hc 0) (hc 1) K hK
  intro z w hz hw
  have hsum : ∑ m ∈ s, (z ^ m 0 * w ^ m 1) • M m =
      (hilbertPairScalarBlock (MvPolynomial.eval ![z, w] a) (MvPolynomial.eval ![z, w] b)
        (MvPolynomial.eval ![z, w] c) (MvPolynomial.eval ![z, w] d) :
          Operator (HilbertPair E)) := by
    ext x
    apply pair_eq_of_coords
    · simp only [pair_sum_fst, pair_sum_snd, pair_smul_fst, pair_smul_snd, M, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, hilbertPairScalarBlock_fst,
        eval_sum_of_support_subset a s hs₁ z w, eval_sum_of_support_subset b s hs₂ z w,
        smul_add, smul_smul, Finset.sum_smul, Finset.sum_add_distrib]
      try rfl
    · simp only [pair_sum_fst, pair_sum_snd, pair_smul_fst, pair_smul_snd, M, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, hilbertPairScalarBlock_snd,
        eval_sum_of_support_subset c s hs₃ z w, eval_sum_of_support_subset d s hs₄ z w,
        smul_add, smul_smul, Finset.sum_smul, Finset.sum_add_distrib]
      try rfl
  rw [hsum]
  exact norm_hilbertPairScalarBlock_le _ _ _ _ K hK (ha z w hz hw)

/-- Entrywise evaluation of a two-by-two scalar polynomial matrix on a
commuting bidisk pair is bounded by any uniform torus norm bound. -/
theorem norm_bidisk_pair_evaluate {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : ContractionTuple 2 E)
    (a b c d : Polynomial 2) (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ u v : ℂ,
      ‖MvPolynomial.eval ![z, w] a * u + MvPolynomial.eval ![z, w] b * v‖ ^ 2 +
        ‖MvPolynomial.eval ![z, w] c * u + MvPolynomial.eval ![z, w] d * v‖ ^ 2 ≤
        K ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :
    ‖hilbertPairBlock (evaluate a T) (evaluate b T) (evaluate c T) (evaluate d T)‖ ≤ K := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨V, P, J, hV, hPJ, hP, hJ, hinter⟩ := exists_bidisk_isometric_dilation T
  let B := hilbertPairBlock (evaluate a V) (evaluate b V) (evaluate c V) (evaluate d V)
  have hB : ‖B‖ ≤ K := norm_bidisk_pair_evaluate_isometries V (fun i x => by
      simpa only [map_zero, dist_zero_right] using (hV i).dist_eq x 0) a b c d K hK ha
  have hp : ‖hilbertPairMap P‖ ≤ 1 := (norm_hilbertPairMap_le P).trans hP
  have hj : ‖hilbertPairMap J‖ ≤ 1 := (norm_hilbertPairMap_le J).trans hJ
  have he : hilbertPairBlock (evaluate a T) (evaluate b T) (evaluate c T) (evaluate d T) =
      (hilbertPairMap P).comp (B.comp (hilbertPairMap J)) := by
    ext x
    apply pair_eq_of_coords <;>
      simp [B, evaluate_intertwines _ T V P hinter, hPJ x.fst, hPJ x.snd, map_add]
  rw [he]
  calc
    _ ≤ ‖hilbertPairMap P‖ * ‖B.comp (hilbertPairMap J)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖hilbertPairMap P‖ * (‖B‖ * ‖hilbertPairMap J‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg (hilbertPairMap P))
    _ ≤ ‖B‖ := (mul_le_of_le_one_left (by positivity) hp).trans
      (mul_le_of_le_one_right (norm_nonneg _) hj)
    _ ≤ K := hB

end

end Tridisk
