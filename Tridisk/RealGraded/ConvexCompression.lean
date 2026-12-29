import Tridisk.RealGraded.MatrixCompression

/-! A finite convex combination of compatible Gram data is realized by
a compression of the corresponding direct sum. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

noncomputable section

variable {a m s : Type*} [Fintype a] [Fintype m] [Fintype s]
  [DecidableEq a] [DecidableEq m] [DecidableEq s]

private def familyMap (w : s → ℝ) (t : s) : Matrix (Grade m) (Grade (m × s)) ℂ
  | .inl _, .inl _ => (Real.sqrt (w t) : ℂ)
  | .inr (.inr _), .inr (.inr _) => (Real.sqrt (w t) : ℂ)
  | .inr (.inl k), .inr (.inl j) => if k = j.1 ∧ t = j.2 then 1 else 0
  | _, _ => 0

def weightedColumns (w : s → ℝ) (u : s → Fin 3 → m → ℂ) :
    Fin 3 → m × s → ℂ := fun i k => (Real.sqrt (w k.2) : ℂ) * u k.2 i k.1

private theorem family_word (w : s → ℝ) (hw : ∀ t, 0 ≤ w t) (hws : ∑ t, w t = 1)
    (u v : s → Fin 3 → m → ℂ) (l : List (Fin 3)) :
    (∑ t, (familyMap w t)ᴴ * wordBlock (u t) (v t) l * familyMap w t) =
      wordBlock (weightedColumns w u) (weightedColumns w v) l := by
  have hs (t : s) : (Real.sqrt (w t) : ℂ) * (Real.sqrt (w t) : ℂ) = (w t : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (hw t))
  have hsum : (∑ t, (w t : ℂ)) = 1 := by exact_mod_cast hws
  ext i j
  rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩
  · simp only [wordBlock, List.map_nil, List.prod_nil, Matrix.mul_one]
    rcases i with x | (x | x) <;> rcases j with y | (y | y) <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, familyMap,
        Fintype.sum_sum_type, Matrix.one_apply, hs, hsum, and_comm, and_left_comm]
    simp [ite_and, Prod.ext_iff, and_comm, eq_comm]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rcases i with x | (x | x) <;> rcases j with y | (y | y) <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, familyMap,
        Fintype.sum_sum_type, gradedBlock, weightedColumns, mul_comm]
    all_goals simp [ite_and, mul_ite, mul_comm]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      gradedBlock_mul]
    rcases i with x | (x | x) <;> rcases j with y | (y | y) <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, familyMap,
        Fintype.sum_sum_type, Fintype.sum_prod_type, cornerBlock, weightedColumns]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [wordBlock_long _ _ _ (by simp)]
    simp [wordBlock_long _ _ _ (by simp : 3 ≤ (b :: c :: d :: l).length)]

/-- If each sample tuple has the same complete comparison, then their
weighted direct sum with a common pair of endpoints has it as well. -/
theorem gradedNorm_weightedColumns (p : a → a → Polynomial 3)
    (w : s → ℝ) (hw : ∀ t, 0 ≤ w t) (hws : ∑ t, w t = 1)
    (u v : s → Fin 3 → m → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t, ‖gradedEval p (u t) (v t)‖ ≤ B) :
    ‖gradedEval p (weightedColumns w u) (weightedColumns w v)‖ ≤ B := by
  let F : Matrix (Grade m × s) (Grade (m × s)) ℂ :=
    fun x y => familyMap w x.2 x.1 y
  let A (t : s) := gradedEval p (u t) (v t)
  have hF : ‖F‖ ≤ 1 := by
    apply opNorm_le_of_sq _ zero_le_one
    intro x
    have hb (t : s) : (F *ᵥ x) (bottom, t) = (Real.sqrt (w t) : ℂ) * x bottom := by
      simp [F, Matrix.mulVec, dotProduct, familyMap, Fintype.sum_sum_type]
    have ht (t : s) : (F *ᵥ x) (top, t) = (Real.sqrt (w t) : ℂ) * x top := by
      simp [F, Matrix.mulVec, dotProduct, familyMap, Fintype.sum_sum_type]
    have hm (k : m) (t : s) : (F *ᵥ x) (middle k, t) = x (middle (k, t)) := by
      simp [F, Matrix.mulVec, dotProduct, familyMap, Fintype.sum_sum_type, Fintype.sum_prod_type,
        ite_and, ite_mul]
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique, one_pow, one_mul]
    simp_rw [hb, ht, hm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw _), ← Finset.sum_mul, hws, one_mul]
    exact le_rfl
  let D : Matrix (a × (Grade m × s)) (a × (Grade m × s)) ℂ := fun i j =>
    if i.2.2 = j.2.2 then A i.2.2 (i.1, i.2.1) (j.1, j.2.1) else 0
  have hD : ‖D‖ ≤ B := by
    apply opNorm_le_of_sq _ hB
    intro x
    have hm (i : a) (k : Grade m) (t : s) : (D *ᵥ x) (i, k, t) =
        (A t *ᵥ fun j => x (j.1, j.2, t)) (i, k) := by
      simp [D, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
    have hswap (f : a → Grade m → s → ℝ) :
        (∑ i, ∑ k, ∑ t, f i k t) = ∑ t, ∑ i, ∑ k, f i k t := by
      have hi (i : a) : (∑ k, ∑ t, f i k t) = ∑ t, ∑ k, f i k t := Finset.sum_comm
      simp_rw [hi]
      exact Finset.sum_comm
    simp only [Fintype.sum_prod_type, hm, Finset.mul_sum]
    rw [hswap, hswap]
    apply Finset.sum_le_sum
    intro t _
    simpa only [Fintype.sum_prod_type, Finset.mul_sum] using
      sum_mulVec_sq_le (A t) (fun j => x (j.1, j.2, t)) (h t)
  have heq : gradedEval p (weightedColumns w u) (weightedColumns w v) =
      amplify (a := a) Fᴴ * D * amplify (a := a) F := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, amplify, D, Matrix.conjTranspose_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', A, gradedEval, MvPolynomial.sum_def]
    have hw' (f : Fin 3 →₀ ℕ) := congrArg (fun D : Matrix (Grade (m × s)) (Grade (m × s)) ℂ =>
      D i.2 j.2) (family_word w hw hws u v (monomialLetters f)).symm
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hw'
    simp_rw [hw', Finset.mul_sum, Finset.sum_mul]
    simp only [F, Finset.mem_univ, if_true]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    have hrot (f : Grade m → Grade m → (Fin 3 →₀ ℕ) → ℂ) :
        (∑ l, ∑ k, ∑ d ∈ (p i.1 j.1).support, f l k d) =
          ∑ d ∈ (p i.1 j.1).support, ∑ l, ∑ k, f l k d := by
      have hl (l : Grade m) : (∑ k, ∑ d ∈ (p i.1 j.1).support, f l k d) =
          ∑ d ∈ (p i.1 j.1).support, ∑ k, f l k d := Finset.sum_comm
      simp_rw [hl]
      exact Finset.sum_comm
    rw [hrot]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq]
  have hF' : ‖(amplify (a := a) F : Matrix (a × (Grade m × s)) (a × Grade (m × s)) ℂ)‖ ≤ 1 :=
    (amplify_norm_le _).trans hF
  have hF'' : ‖(amplify (a := a) Fᴴ : Matrix (a × Grade (m × s)) (a × (Grade m × s)) ℂ)‖ ≤ 1 :=
    (amplify_norm_le _).trans (by rwa [Matrix.l2_opNorm_conjTranspose])
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) hF').trans <|
    (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hF'').trans hD

end
end Tridisk.RealGraded
