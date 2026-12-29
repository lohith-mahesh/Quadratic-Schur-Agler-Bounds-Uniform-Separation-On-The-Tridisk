import Tridisk.RealGraded.CompactConvexHull
import Tridisk.RealGraded.ComparableGramPairs

/-! Every feasible Gram pair is a finite mixture of one-sided pairs and
pairs of rank-one forms. The compact generating set may contain points
that are not themselves extreme. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix

noncomputable section

def vectorGram (x : Fin 3 → ℝ) : RealGram 3 := fun i j => x i * x j

def ThinGramPair (K : RealGram 3 × RealGram 3) : Prop :=
  (K ∈ GramPairs 3 ∧ (K.1 = 0 ∨ K.2 = 0)) ∨
    ∃ x y : Fin 3 → ℝ, (∀ i, (x i)^2 + (y i)^2 ≤ 1) ∧
      K = (vectorGram x, vectorGram y)

private theorem rank_zero_psd {A : RealGram 3} (hA : A.PosSemidef) (h : A.rank = 0) : A = 0 := by
  obtain ⟨F, _, hF, _⟩ := exists_fullColumnFactor_of_posSemidef hA
  haveI : IsEmpty (Fin A.rank) := ⟨fun i => by have hi := i.isLt; omega⟩
  ext i j
  conv_lhs => rw [hF]
  simp [Matrix.mul_apply]

private theorem rank_one_psd {A : RealGram 3} (hA : A.PosSemidef) (h : A.rank = 1) :
    ∃ x : Fin 3 → ℝ, A = vectorGram x := by
  obtain ⟨F, _, hF, _⟩ := exists_fullColumnFactor_of_posSemidef hA
  let k₀ : Fin A.rank := ⟨0, by omega⟩
  haveI : Unique (Fin A.rank) :=
    { default := k₀
      uniq := fun k => Fin.ext (by have hk := k.isLt; dsimp [k₀]; omega) }
  refine ⟨fun i => F i k₀, ?_⟩
  ext i j
  conv_lhs => rw [hF]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vectorGram, show (default : Fin A.rank) = k₀ from Subsingleton.elim _ _]

private theorem extremeGramPairs_thin {K : RealGram 3 × RealGram 3}
    (h : K ∈ (GramPairs 3).extremePoints ℝ) : ThinGramPair K := by
  rcases extremeGramPairs_cases h with hx | hy | ⟨hx, hy⟩
  · exact Or.inl ⟨h.1, Or.inl (rank_zero_psd h.1.1 hx)⟩
  · exact Or.inl ⟨h.1, Or.inr (rank_zero_psd h.1.2.1 hy)⟩
  · obtain ⟨x, hX⟩ := rank_one_psd h.1.1 hx
    obtain ⟨y, hY⟩ := rank_one_psd h.1.2.1 hy
    refine Or.inr ⟨x, y, fun i => ?_, Prod.ext hX hY⟩
    have hn := h.1.2.2 i
    rw [hX, hY] at hn
    simpa [vectorGram, pow_two] using hn

private theorem compact_thinGramPairs : IsCompact {K : RealGram 3 × RealGram 3 | ThinGramPair K} := by
  let s₀ : Set (RealGram 3 × RealGram 3) :=
    GramPairs 3 ∩ ({K | K.1 = 0} ∪ {K | K.2 = 0})
  let t : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := {v | ∀ i, (v.1 i)^2 + (v.2 i)^2 ≤ 1}
  let f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → RealGram 3 × RealGram 3 :=
    fun v => (vectorGram v.1, vectorGram v.2)
  have hc₀ : IsCompact s₀ := (gramPairs_isCompact 3).inter_right
    ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const))
  have hc : IsCompact t := by
    let box : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
    have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have ht : IsClosed t := by
      have he : t = ⋂ i : Fin 3, {v : (Fin 3 → ℝ) × (Fin 3 → ℝ) | (v.1 i)^2 + (v.2 i)^2 ≤ 1} := by
        ext v
        simp [t]
      rw [he]
      apply isClosed_iInter
      intro i
      exact isClosed_le ((((continuous_apply i).comp continuous_fst).pow 2).add
        (((continuous_apply i).comp continuous_snd).pow 2)) continuous_const
    refine (hb.prod hb).of_isClosed_subset ht ?_
    intro v hv
    simp only [box, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun i => abs_le.mp ?_, fun i => abs_le.mp ?_⟩ <;>
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp <;>
      rw [sq_abs, one_pow]
    · exact (le_add_of_nonneg_right (sq_nonneg (v.2 i))).trans (hv i)
    · exact (le_add_of_nonneg_left (sq_nonneg (v.1 i))).trans (hv i)
  have hf : Continuous f := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_fst)
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact ((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_snd)
  have he : {K : RealGram 3 × RealGram 3 | ThinGramPair K} = s₀ ∪ f '' t := by
    ext K
    simp only [ThinGramPair, Set.mem_setOf_eq, s₀, Set.mem_union, Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro (h | ⟨x, y, hx, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(x,y), hx, rfl⟩
    · rintro (h | ⟨⟨x,y⟩, hx, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,y,hx,rfl⟩
  rw [he]
  exact hc₀.union (hc.image hf)

theorem gramPairs_finiteDecomposition (K : RealGram 3 × RealGram 3) (hK : K ∈ GramPairs 3) :
    ∃ (s : Type) (_ : Fintype s) (w : s → ℝ) (L : s → RealGram 3 × RealGram 3),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧ (∀ t, ThinGramPair (L t)) ∧
        (∑ t, w t • L t) = K := by
  let E := RealGram 3
  letI : NormedAddCommGroup E := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ E := Matrix.normedSpace
  have hclosed := (compact_convexHull compact_thinGramPairs).isClosed
  have hsub : (GramPairs 3).extremePoints ℝ ⊆ {K | ThinGramPair K} :=
    fun _ h => extremeGramPairs_thin h
  have hmem : K ∈ convexHull ℝ {K | ThinGramPair K} := by
    have hk := closure_convexHull_extremePoints (gramPairs_isCompact 3) (gramPairs_convex 3)
    have hmono := closure_mono (convexHull_mono (𝕜 := ℝ) hsub)
    rw [hk, hclosed.closure_eq] at hmono
    exact hmono hK
  exact mem_convexHull_iff_exists_fintype.mp hmem

end
end Tridisk.RealGraded
