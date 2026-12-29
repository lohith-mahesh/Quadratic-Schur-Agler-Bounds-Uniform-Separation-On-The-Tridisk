import Tridisk.FiniteMoments.OrbitGram
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Graded amplification

A backward shift on a finite Hilbert direct sum lifts each commuting contraction
without increasing its norm. A word of length at least the number of grades
vanishes; a shorter word acts by its original value with the grades shifted.
-/

namespace Tridisk.FiniteMoments

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Grades (n : ℕ) (E : Type) := PiLp 2 (fun _ : Fin n => E)

private noncomputable def gradeMap (n k : ℕ) (A : Operator E) : Grades n E →ₗ[ℂ] Grades n E where
  toFun u := fun i => if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0
  map_add' u v := by
    funext i
    change (if h : i.val + k < n then A ((u + v) ⟨i.val + k, h⟩) else 0) =
      (if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0) +
      (if h : i.val + k < n then A (v ⟨i.val + k, h⟩) else 0)
    by_cases h : i.val + k < n <;> simp [h, PiLp.add_apply]
  map_smul' c u := by
    funext i
    change (if h : i.val + k < n then A ((c • u) ⟨i.val + k, h⟩) else 0) =
      c • (if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0)
    by_cases h : i.val + k < n <;> simp [h, PiLp.smul_apply]

private theorem gradeMap_apply (n k : ℕ) (A : Operator E) (u : Grades n E) (i : Fin n) :
    gradeMap n k A u i = if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0 := rfl

private theorem gradeMap_bound (n k : ℕ) (A : Operator E) (u : Grades n E) :
    ‖gradeMap n k A u‖ ≤ ‖A‖ * ‖u‖ := by
  classical
  let s := Finset.univ.filter fun i : Fin n => i.val + k < n
  let e (i : Fin n) := if h : i.val + k < n then ⟨i.val + k, h⟩ else i
  have he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := by
    intro a ha b hb hh
    have ha' : a.val + k < n := (Finset.mem_filter.mp ha).2
    have hb' : b.val + k < n := (Finset.mem_filter.mp hb).2
    have hval := congrArg Fin.val hh
    dsimp only [e] at hval
    rw [dif_pos ha', dif_pos hb'] at hval
    exact Fin.ext (Nat.add_right_cancel hval)
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← pow_two, ← pow_two, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [gradeMap_apply]
  have hterm (i : Fin n) :
      ‖(if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0)‖ ^ 2 ≤
      if i.val + k < n then ‖A‖ ^ 2 * ‖u (e i)‖ ^ 2 else 0 := by
    by_cases h : i.val + k < n
    · rw [dif_pos h, if_pos h]
      dsimp only [e]
      rw [dif_pos h, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
    · simp [h]
  calc
    _ ≤ ∑ i : Fin n, if i.val + k < n then ‖A‖ ^ 2 * ‖u (e i)‖ ^ 2 else 0 :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ‖A‖ ^ 2 * ∑ j ∈ s.image e, ‖u j‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_image he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sq_nonneg _)

/-- Apply an operator after moving the source coordinate by k grades. -/
noncomputable def gradeOperator (n k : ℕ) (A : Operator E) : Operator (Grades n E) :=
  (gradeMap n k A).mkContinuous ‖A‖ (gradeMap_bound n k A)

@[simp] theorem gradeOperator_apply (n k : ℕ) (A : Operator E)
    (u : Grades n E) (i : Fin n) :
    gradeOperator n k A u i =
      if h : i.val + k < n then A (u ⟨i.val + k, h⟩) else 0 := rfl

theorem gradeOperator_norm_le (n k : ℕ) (A : Operator E) :
    ‖gradeOperator n k A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

@[simp] theorem gradeOperator_one (n : ℕ) :
    gradeOperator n 0 (1 : Operator E) = 1 := by
  ext u i
  simp [i.isLt]

theorem gradeOperator_mul (n k l : ℕ) (A B : Operator E) :
    gradeOperator n k A * gradeOperator n l B = gradeOperator n (k + l) (A * B) := by
  ext u i
  simp only [ContinuousLinearMap.mul_apply, gradeOperator_apply]
  by_cases h : i.val + k + l < n
  · have hk : i.val + k < n := by omega
    have hk' : i.val + (k + l) < n := by omega
    rw [dif_pos hk, dif_pos h, dif_pos hk']
    have hi : (⟨i.val + k + l, h⟩ : Fin n) = ⟨i.val + (k + l), hk'⟩ :=
      Fin.ext (Nat.add_assoc ..)
    rw [hi]
  · have hk' : ¬ i.val + (k + l) < n := by omega
    rw [dif_neg hk']
    by_cases hk : i.val + k < n
    · rw [dif_pos hk, dif_neg h, map_zero]
    · rw [dif_neg hk]

theorem gradeOperator_eq_zero (n k : ℕ) (h : n ≤ k) (A : Operator E) :
    gradeOperator n k A = 0 := by
  ext u i
  have hi : ¬ i.val + k < n := by omega
  simp [hi]

/-- The simultaneous one-grade shift of a commuting contraction tuple. -/
noncomputable def gradeTuple {d : ℕ} (n : ℕ) (T : ContractionTuple d E) :
    ContractionTuple d (Grades n E) where
  operator i := gradeOperator n 1 (T.operator i)
  contractive i := (gradeOperator_norm_le ..).trans (T.contractive i)
  commutes i j := by
    change gradeOperator n 1 (T.operator i) * gradeOperator n 1 (T.operator j) =
      gradeOperator n 1 (T.operator j) * gradeOperator n 1 (T.operator i)
    rw [gradeOperator_mul, gradeOperator_mul, T.commutes i j]

theorem gradeTuple_word {d : ℕ} (n : ℕ) (T : ContractionTuple d E) (w : List (Fin d)) :
    (w.map (gradeTuple n T).operator).prod = gradeOperator n w.length (w.map T.operator).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    change gradeOperator n 1 (T.operator i) * gradeOperator n w.length (w.map T.operator).prod = _
    rw [gradeOperator_mul, Nat.add_comm]

theorem gradeTuple_jointlyNilpotent {d N : ℕ} (T : ContractionTuple d E) :
    JointlyNilpotent (gradeTuple (N + 1) T) N := by
  intro w hw
  rw [gradeTuple_word, gradeOperator_eq_zero _ _ hw]

end Tridisk.FiniteMoments
