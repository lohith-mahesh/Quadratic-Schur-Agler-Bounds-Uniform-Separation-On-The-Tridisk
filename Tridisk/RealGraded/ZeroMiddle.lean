import Tridisk.RealGraded.MatrixCompression

/-! Extra middle coordinates on which all generators vanish carry only
the constant coefficient, not an additional larger operator norm. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm

noncomputable section

variable {a m n : Type*} [Fintype a] [Fintype m] [Fintype n]
  [DecidableEq a] [DecidableEq m] [DecidableEq n]

def padMiddle (u : Fin 3 → m → ℂ) : Fin 3 → m ⊕ n → ℂ :=
  fun i => Sum.elim (u i) 0

private def gradeKeep : Grade m → Grade (m ⊕ n)
  | .inl _ => bottom
  | .inr (.inl j) => middle (.inl j)
  | .inr (.inr _) => top

private def gradeSplit : Grade (m ⊕ n) ≃ Grade m ⊕ n where
  toFun
    | .inl _ => .inl bottom
    | .inr (.inl (.inl j)) => .inl (middle j)
    | .inr (.inl (.inr j)) => .inr j
    | .inr (.inr _) => .inl top
  invFun
    | .inl j => gradeKeep j
    | .inr j => middle (.inr j)
  left_inv := by rintro (⟨⟩ | ((j | j) | ⟨⟩)) <;> rfl
  right_inv := by rintro ((⟨⟩ | (j | ⟨⟩)) | j) <;> rfl

private def indexSplit : (a × Grade (m ⊕ n)) ≃ (a × Grade m) ⊕ (a × n) :=
  (Equiv.prodCongr (.refl a) gradeSplit).trans (Equiv.prodSumDistrib _ _ _)

private theorem padded_word (u v : Fin 3 → m → ℂ) (l : List (Fin 3)) (i j : Grade m ⊕ n) :
    wordBlock (padMiddle u) (padMiddle v) l (gradeSplit.symm i) (gradeSplit.symm j) =
      match i, j with
      | .inl i, .inl j => wordBlock u v l i j
      | .inr i, .inr j => if l = [] ∧ i = j then 1 else 0
      | _, _ => 0 := by
  rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
  · have hi (i j : Grade m ⊕ n) : (gradeSplit (m := m) (n := n)).symm i =
        gradeSplit.symm j ↔ i = j := gradeSplit.symm.injective.eq_iff
    rcases i with i | i <;> rcases j with j | j <;>
      simp [wordBlock, Matrix.one_apply, hi]
  · rcases i with (i | (i | i)) | i <;> rcases j with (j | (j | j)) | j <;>
      simp [wordBlock, gradeSplit, gradeKeep, gradedBlock, padMiddle]
  · rcases i with (i | (i | i)) | i <;> rcases j with (j | (j | j)) | j <;>
      simp [wordBlock, gradeSplit, gradeKeep, gradedBlock, cornerBlock, padMiddle, Fintype.sum_sum_type]
  · rw [wordBlock_long _ _ _ (by simp)]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [wordBlock_long _ _ _ (by simp : 3 ≤ (b :: c :: d :: l).length)]

private theorem monomialLetters_nil_iff (d : Fin 3 →₀ ℕ) : monomialLetters d = [] ↔ d = 0 := by
  rw [← List.length_eq_zero_iff]
  simp [monomialLetters, Finset.sum_eq_zero_iff_of_nonneg, Finsupp.ext_iff, Fin.forall_fin_succ]


/-- Adjoining zero generators on new middle coordinates preserves every
bound also valid for the scalar evaluation at zero. -/
theorem gradedNorm_padMiddle_le (p : a → a → Polynomial 3) (u v : Fin 3 → m → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (h : ‖gradedEval p u v‖ ≤ B) (h₀ : ‖scalarEval p 0‖ ≤ B) :
    ‖gradedEval p (padMiddle (n := n) u) (padMiddle (n := n) v)‖ ≤ B := by
  let A := gradedEval p u v
  let C := bySample (s := n) (fun _ => scalarEval p 0)
  let R := Matrix.fromBlocks A 0 0 C
  let S := gradedEval p (padMiddle (n := n) u) (padMiddle (n := n) v)
  have heq (i j : a × Grade (m ⊕ n)) : S i j = R (indexSplit i) (indexSplit j) := by
    rcases i with ⟨i, ii⟩
    rcases j with ⟨j, jj⟩
    obtain ⟨ii, rfl⟩ := gradeSplit.symm.surjective ii
    obtain ⟨jj, rfl⟩ := gradeSplit.symm.surjective jj
    rcases ii with ii | ii <;> rcases jj with jj | jj
    · simp [S, R, A, gradedEval, indexSplit, Equiv.prodSumDistrib, padded_word]
    · simp [S, R, gradedEval, indexSplit, Equiv.prodSumDistrib, padded_word]
    · simp [S, R, gradedEval, indexSplit, Equiv.prodSumDistrib, padded_word]
    · simp [S, R, C, bySample, gradedEval, indexSplit, Equiv.prodSumDistrib, padded_word,
        monomialLetters_nil_iff, scalarEval_eq_sum, MvPolynomial.sum_def, wordValue]
      by_cases hij : ii = jj
      · subst jj
        simp only [and_true, if_true]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d = 0
        · subst d
          simp [monomialLetters, wordValue]
        · rw [if_neg hd]
          have hn : monomialLetters d ≠ [] := mt (monomialLetters_nil_iff d).mp hd
          rcases hl : monomialLetters d with _ | ⟨i, l⟩
          · exact (hn hl).elim
          · simp [wordValue, hl]
      · simp [hij]
  have hR : ‖R‖ ≤ B := by
    apply opNorm_le_of_sq _ hB
    intro x
    have ha := sum_mulVec_sq_le A (fun i => x (.inl i)) h
    have hc := sum_mulVec_sq_le C (fun i => x (.inr i))
      (bySample_norm_le _ hB (fun _ => h₀))
    simp only [R, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add, Sum.elim_inl, Sum.elim_inr, mul_add]
    exact add_le_add ha hc
  change ‖S‖ ≤ B
  apply opNorm_le_of_sq _ hB
  intro x
  let y := x ∘ indexSplit.symm
  have hmul (i : a × Grade (m ⊕ n)) : (S *ᵥ x) i = (R *ᵥ y) (indexSplit i) := by
    simp only [Matrix.mulVec, dotProduct, heq]
    exact Fintype.sum_equiv indexSplit _ _ (fun j => by simp [y])
  simp only [hmul]
  have h₁ := Fintype.sum_equiv indexSplit (fun i => ‖(R *ᵥ y) (indexSplit i)‖ ^ 2)
    (fun i => ‖(R *ᵥ y) i‖ ^ 2) (fun _ => rfl)
  have h₂ := Fintype.sum_equiv indexSplit (fun i => ‖x i‖ ^ 2)
    (fun i => ‖y i‖ ^ 2) (fun i => by simp [y])
  rw [h₁, h₂]
  exact sum_mulVec_sq_le R y hR

end
end Tridisk.RealGraded
