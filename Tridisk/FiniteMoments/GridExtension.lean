import Tridisk.FiniteMoments.GramMaximum
import Tridisk.FiniteMoments.GridWrap

/-! # Zero extension from the degree ball to the monomial box -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix BigOperators ComplexOrder

variable {N : ℕ}

noncomputable section

local instance (K : ℕ) : DecidableEq (DegreeBall 3 K) := Classical.decEq _

def ballEmbedding (N : ℕ) : DegreeBall 3 N ↪ Box (N+1) where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le <| (Finset.single_le_sum
    (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)).trans a.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

noncomputable def restrictMatrix (N : ℕ) : Matrix (DegreeBall 3 N) (Box (N+1)) ℂ :=
  fun a b => if ballEmbedding N a = b then 1 else 0

theorem restrictMatrix_mulVec (x : Box (N+1) → ℂ) (a : DegreeBall 3 N) :
    (restrictMatrix N *ᵥ x) a = x (ballEmbedding N a) := by
  simp [Matrix.mulVec, dotProduct, restrictMatrix, ite_mul, Finset.sum_ite_eq']

noncomputable def extendGram (G : Gram 3 N) : Matrix (Box (N+1)) (Box (N+1)) ℂ :=
  (restrictMatrix N)ᴴ * G * restrictMatrix N

theorem extendGram_psd {G : Gram 3 N} (hG : G.PosSemidef) : (extendGram G).PosSemidef :=
  hG.conjTranspose_mul_mul_same _

theorem extendGram_energy (G : Gram 3 N) (x : Box (N+1) → ℂ) :
    energy (extendGram G) x = gramEnergy G (x ∘ ballEmbedding N) := by
  let R := restrictMatrix N
  have h : star x ⬝ᵥ (Rᴴ * G * R) *ᵥ x = star (R *ᵥ x) ⬝ᵥ G *ᵥ (R *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  change (star x ⬝ᵥ (Rᴴ * G * R) *ᵥ x).re = _
  rw [h]
  dsimp only [R, gramEnergy]
  rw [show restrictMatrix N *ᵥ x = x ∘ ballEmbedding N from funext (restrictMatrix_mulVec x)]

private theorem restrictMatrix_vecMul (x : DegreeBall 3 N → ℂ) (b : Box (N+1)) :
    (x ᵥ* restrictMatrix N) b =
      if h : b ∈ Set.range (ballEmbedding N) then x (Classical.choose h) else 0 := by
  classical
  by_cases h : b ∈ Set.range (ballEmbedding N)
  · rw [dif_pos h]
    obtain ⟨a, ha⟩ := h
    have hc : Classical.choose (show b ∈ Set.range (ballEmbedding N) from ⟨a, ha⟩) = a :=
      (ballEmbedding N).injective ((Classical.choose_spec
        (show b ∈ Set.range (ballEmbedding N) from ⟨a, ha⟩)).trans ha.symm)
    rw [hc]
    subst b
    simp [Matrix.vecMul, dotProduct, restrictMatrix, (ballEmbedding N).injective.eq_iff,
      Finset.sum_ite_eq']
  · simp only [dif_neg h, Matrix.vecMul, dotProduct, restrictMatrix]
    apply Finset.sum_eq_zero
    intro a ha
    simp [show ballEmbedding N a ≠ b from (fun h' => h ⟨a, h'⟩)]

theorem extendGram_entry_le {G : Gram 3 N} (hG : IsFeasibleGram G) (b c : Box (N+1)) :
    ‖extendGram G b c‖ ≤ 1 := by
  classical
  by_cases hb : b ∈ Set.range (ballEmbedding N)
  · obtain ⟨a, rfl⟩ := hb
    have hrow : ((restrictMatrix N)ᴴ) (ballEmbedding N a) =
        Pi.single a (1 : ℂ) := by
      ext k
      by_cases hka : k = a
      · subst k; simp [restrictMatrix]
      · simp [hka, Ne.symm hka, restrictMatrix, (ballEmbedding N).injective.eq_iff]
    rw [extendGram, Matrix.mul_assoc]
    change ‖((restrictMatrix N)ᴴ (ballEmbedding N a)) ⬝ᵥ (fun j => (G * restrictMatrix N) j c)‖ ≤ 1
    rw [hrow, single_one_dotProduct]
    change ‖((G a) ᵥ* restrictMatrix N) c‖ ≤ 1
    rw [restrictMatrix_vecMul]
    split
    · exact feasibleGram_entry_norm_le_one hG _ _
    · simp
  · have hrow : ((restrictMatrix N)ᴴ) b = 0 := by
      ext k
      simp [restrictMatrix, show ballEmbedding N k ≠ b from (fun h => hb ⟨k, h⟩)]
    rw [extendGram, Matrix.mul_assoc, Matrix.mul_apply, hrow]
    simp

private theorem vectorShift_single (i : Fin 3) (a : DegreeBall 3 N) (c : ℂ) :
    vectorShift N i (Pi.single a c) =
      match shift i a with
      | some b => Pi.single b c
      | none => 0 := by
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (DegreeBall 3 N)
  change e (shiftLinear ℂ N i (e.symm (Pi.single a c))) = _
  rw [show e.symm (Pi.single a c) = Finsupp.single a c from
    Finsupp.linearEquivFunOnFinite_symm_single .., shiftLinear, translate_single]
  change _ = match advance a (coordinate i) with
    | some b => Pi.single b c
    | none => 0
  cases h : advance a (coordinate i) <;> simp [e, h]

private theorem shift_some_iff (i : Fin 3) (a b : DegreeBall 3 N) :
    shift i a = some b ↔ a.val + coordinate i = b.val := by
  unfold shift advance
  by_cases h : degree (a.val + coordinate i) ≤ N
  · rw [dif_pos h, Option.some_inj]
    exact Subtype.ext_iff
  · simp only [dif_neg h, reduceCtorEq, false_iff]
    intro heq
    exact h (heq.symm ▸ b.property)

private theorem previous_embedding_iff (i : Fin 3) (a b : DegreeBall 3 N)
    (hb : ballEmbedding N b i ≠ 0) :
    previous i (ballEmbedding N b) = ballEmbedding N a ↔ a.val + coordinate i = b.val := by
  rw [funext_iff, funext_iff]
  constructor <;> intro h j
  · specialize h j
    have hn := congrArg Fin.val h
    by_cases hij : j = i
    · subst j
      have hh : b.val i ≠ 0 := fun h => hb (Fin.ext h)
      have hn' : ((ballEmbedding N b i) - (1 : Fin (N+1))).val = (ballEmbedding N a i).val := by
        simpa [previous] using hn
      rw [Fin.coe_sub_one, if_neg hb] at hn'
      change b.val i - 1 = a.val i at hn'
      simp [coordinate]
      omega
    · simp [previous, coordinate, Function.update_of_ne hij, hij, ballEmbedding] at hn ⊢
      exact hn.symm
  · specialize h j
    apply Fin.ext
    by_cases hij : j = i
    · subst j
      simp [previous, coordinate, Fin.coe_sub_one, hb] at h ⊢
      change b.val i - 1 = a.val i
      omega
    · simp [previous, coordinate, Function.update_of_ne hij, hij, ballEmbedding] at h ⊢
      exact h.symm

private theorem shift_some_nonzero (i : Fin 3) (a b : DegreeBall 3 N)
    (h : shift i a = some b) : ballEmbedding N b i ≠ 0 := by
  intro hb
  have hc := congrArg Fin.val hb
  change b.val i = 0 at hc
  have heq := congrFun ((shift_some_iff i a b).mp h) i
  simp [coordinate, hc] at heq

theorem extendGram_unwrapped (G : Gram 3 N) (hG : IsFeasibleGram G)
    (i : Fin 3) (x : Box (N+1) → ℂ) :
    energy (extendGram G) (wrap 0 i x) ≤ energy (extendGram G) x := by
  rw [extendGram_energy, extendGram_energy]
  let R := (restrictMatrix N).mulVecLin
  have hRx (x : Box (N+1) → ℂ) : R x = x ∘ ballEmbedding N :=
    funext (restrictMatrix_mulVec x)
  have heq : R.comp (wrap 0 i) = (vectorShift N i).comp R := by
    classical
    apply LinearMap.pi_ext
    intro t c
    by_cases ht : t ∈ Set.range (ballEmbedding N)
    · obtain ⟨a, rfl⟩ := ht
      have hr : R (Pi.single (ballEmbedding N a) c) = Pi.single a c := by
        rw [hRx]
        funext b
        simp [Function.comp_apply, Pi.single_apply, (ballEmbedding N).injective.eq_iff]
      simp only [LinearMap.comp_apply, hr, vectorShift_single]
      funext b
      rw [hRx]
      change (if ballEmbedding N b i = 0 then (0 : ℂ) else 1) *
        (Pi.single (ballEmbedding N a) c : Box (N+1) → ℂ) (previous i (ballEmbedding N b)) = _
      by_cases hb : ballEmbedding N b i = 0
      · have hnb : shift i a ≠ some b := fun hh => shift_some_nonzero i a b hh hb
        cases h : shift i a with
        | none => simp [h, hb]
        | some v =>
          have hn : v ≠ b := fun hv => hnb (hv ▸ h)
          simp [h, hb, Pi.single_apply, Ne.symm hn, hn]
      · have hh : previous i (ballEmbedding N b) = ballEmbedding N a ↔ shift i a = some b :=
          (previous_embedding_iff i a b hb).trans (shift_some_iff i a b).symm
        cases h : shift i a with
        | none => simp [h, hb, Pi.single_apply, hh]
        | some v => simp [h, hb, Pi.single_apply, hh, eq_comm]
    · have hr : R (Pi.single t c) = 0 := by
        rw [hRx]
        funext b
        simp [Function.comp_apply, Pi.single_apply, show ballEmbedding N b ≠ t from
          (fun h => ht ⟨b, h⟩)]
      simp only [LinearMap.comp_apply, hr, map_zero]
      funext b
      rw [hRx]
      change (if ballEmbedding N b i = 0 then (0 : ℂ) else 1) *
        (Pi.single t c : Box (N+1) → ℂ) (previous i (ballEmbedding N b)) = 0
      by_cases hb : ballEmbedding N b i = 0
      · simp [hb]
      · have hh : b.val i ≠ 0 := fun h => hb (Fin.ext h)
        let a : Exponent 3 := Function.update b.val i (b.val i - 1)
        have ha : degree a ≤ N := by
          refine le_trans (Finset.sum_le_sum fun j _ => ?_) b.property
          by_cases hj : j = i
          · subst j; simp [a]
          · simp [a, Function.update_of_ne hj]
        have hae : previous i (ballEmbedding N b) = ballEmbedding N ⟨a, ha⟩ := by
          rw [previous_embedding_iff i _ _ hb]
          funext j
          by_cases hj : j = i
          · subst j; simp [a, coordinate]; omega
          · simp [a, coordinate, Function.update_of_ne hj, hj]
        have hne : previous i (ballEmbedding N b) ≠ t :=
          fun h => ht ⟨⟨a, ha⟩, hae.symm.trans h⟩
        simp [hb, Pi.single_apply, hne]
  rw [← hRx, ← hRx, ← LinearMap.comp_apply, heq, LinearMap.comp_apply]
  exact gramEnergy_vectorShift_le hG i _

theorem wrap_single_ball (w : ℂ) (i : Fin 3) (a b : DegreeBall 3 N)
    (hb : a.val + coordinate i = b.val) :
    wrap w i (Pi.single (ballEmbedding N a) 1) = Pi.single (ballEmbedding N b) 1 := by
  have hn := shift_some_nonzero i a b ((shift_some_iff i a b).mpr hb)
  have he := (previous_embedding_iff i a b hn).mpr hb
  funext c
  by_cases hc : c = ballEmbedding N b
  · subst c
    rw [Pi.single_eq_same]
    change (if ballEmbedding N b i = 0 then w else 1) *
      (Pi.single (ballEmbedding N a) 1 : Box (N+1) → ℂ) (previous i (ballEmbedding N b)) = 1
    rw [if_neg hn, one_mul, he, Pi.single_eq_same]
  · have hnc : previous i c ≠ ballEmbedding N a := by
      intro hh
      exact hc ((previous i).injective (hh.trans he.symm))
    simp [wrap, Pi.single_apply, hnc, hc]

theorem restrict_polynomialBox_single {a b : DegreeBall 3 N} (c : ℂ) :
    (Pi.single (ballEmbedding N a) c : Box (N+1) → ℂ) (ballEmbedding N b) =
      (Pi.single a c : DegreeBall 3 N → ℂ) b := by
  classical
  simp [Pi.single_apply, (ballEmbedding N).injective.eq_iff]

end

end Tridisk.FiniteMoments.Grid
