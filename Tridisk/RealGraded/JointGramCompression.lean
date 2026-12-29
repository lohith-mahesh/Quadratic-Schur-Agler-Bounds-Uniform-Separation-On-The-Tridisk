import Tridisk.RealGraded.GramIsometry
import Tridisk.RealGraded.MiddleCompression
import Tridisk.RealGraded.ZeroMiddle

/-! A real graded evaluation depends, up to a constant-only summand,
on the joint Gram of the incoming and outgoing columns. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate

noncomputable section

variable {a m n : Type*} [Fintype a] [Fintype m] [Fintype n]
  [DecidableEq a] [DecidableEq m] [DecidableEq n]

private def jointVec (u v : Fin 3 → n → ℂ) : Fin 3 ⊕ Fin 3 → Euc n
  | .inl i => eucVec (u i)
  | .inr i => eucVec (fun j => conj (v i j))

/-- A comparison transfers between arbitrary finite middle dimensions
whenever the joint Gram agrees and the constant block satisfies the bound. -/
theorem gradedNorm_le_of_jointGram (p : a → a → Polynomial 3)
    (u v : Fin 3 → n → ℂ) (U V : Fin 3 → m → ℂ)
    (h : ∀ i j, ⟪jointVec u v i, jointVec u v j⟫_ℂ =
      ⟪jointVec U V i, jointVec U V j⟫_ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hTarget : ‖gradedEval p U V‖ ≤ B) (h₀ : ‖scalarEval p 0‖ ≤ B) :
    ‖gradedEval p u v‖ ≤ B := by
  obtain ⟨J, hJ, hcol⟩ := exists_gramIsometry (jointVec u v) (jointVec U V) h
  have hu (i : Fin 3) : Jᴴ *ᵥ padMiddle (n := n) U i = u i := by
    have hcol' : J *ᵥ u i = padMiddle (n := n) U i := hcol (.inl i)
    rw [← hcol', mulVec_mulVec, hJ, one_mulVec]
  have hv (i : Fin 3) : padMiddle (n := n) V i ᵥ* J = v i := by
    have hcol' : J *ᵥ (fun j => conj (v i j)) =
        fun j => conj (padMiddle (n := n) V i j) := by
      have hh := hcol (.inr i)
      change (J *ᵥ fun j => conj (v i j)) = Sum.elim (fun j => conj (V i j)) 0 at hh
      rw [hh]
      funext j
      rcases j with j | j <;> simp [jointVec, padMiddle]
    have he : Jᴴ *ᵥ (fun j => conj (padMiddle (n := n) V i j)) =
        fun j => conj (v i j) := by rw [← hcol', mulVec_mulVec, hJ, one_mulVec]
    have he' := congrArg star he
    rwa [star_mulVec, conjTranspose_conjTranspose,
      show star (fun j => conj (padMiddle (n := n) V i j)) = padMiddle (n := n) V i by
        funext j; simp,
      show star (fun j => conj (v i j)) = v i by funext j; simp] at he'
  have h₂ (i j : Fin 3) :
      (∑ k, padMiddle (n := n) V i k * padMiddle (n := n) U j k) = ∑ k, v i k * u j k := by
    have he := (h (.inr i) (.inl j)).symm
    simpa [jointVec, PiLp.inner_apply, RCLike.inner_apply', mul_comm, padMiddle, Fintype.sum_sum_type] using he
  exact (gradedNorm_middle_compression p J u v _ _ hJ hu hv h₂).trans
    (gradedNorm_padMiddle_le p U V hB hTarget h₀)

theorem gradedNorm_le_of_threeGrams
    (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ) (U V : Fin 3 → m → ℂ)
    (hu : ∀ i j, (∑ k, conj (u i k) * u j k) = ∑ k, conj (U i k) * U j k)
    (hv : ∀ i j, (∑ k, v i k * conj (v j k)) = ∑ k, V i k * conj (V j k))
    (hm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, V i k * U j k)
    {B : ℝ} (hB : 0 ≤ B) (hTarget : ‖gradedEval p U V‖ ≤ B) (h₀ : ‖scalarEval p 0‖ ≤ B) :
    ‖gradedEval p u v‖ ≤ B := by
  apply gradedNorm_le_of_jointGram _ _ _ _ _ _ hB hTarget h₀
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [jointVec, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using hu i j
  · rw [← inner_conj_symm (𝕜 := ℂ) (jointVec u v (.inl i)) (jointVec u v (.inr j)),
      ← inner_conj_symm (𝕜 := ℂ) (jointVec U V (.inl i)) (jointVec U V (.inr j))]
    congr 1
    simpa [jointVec, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using hm j i
  · simpa [jointVec, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using hm i j
  · simpa [jointVec, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using hv i j

end
end Tridisk.RealGraded
