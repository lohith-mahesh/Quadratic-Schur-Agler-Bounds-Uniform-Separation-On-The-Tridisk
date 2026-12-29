import Tridisk.FiniteMoments.GradedAmplification
import Mathlib.Order.Interval.Finset.Fin

/-!
# Exact Fejér corners

Compressing a graded lift between two constant grade vectors multiplies each
monomial corner by the fraction of grades where the shift fits.
-/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem gradeOperator_pow (n k : ℕ) (A : Operator E) :
    (gradeOperator n 1 A) ^ k = gradeOperator n k (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, gradeOperator_mul]

private theorem gradeOperator_prod (n : ℕ) (l : List (ℕ × Operator E)) :
    (l.map fun a => gradeOperator n a.1 a.2).prod =
      gradeOperator n (l.map Prod.fst).sum (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, gradeOperator_mul]

theorem gradeTuple_monomial {d : ℕ} (n : ℕ) (T : ContractionTuple d E)
    (m : Fin d →₀ ℕ) :
    (List.ofFn fun i => (gradeTuple n T).operator i ^ m i).prod =
      gradeOperator n (degree m) (List.ofFn fun i => T.operator i ^ m i).prod := by
  simpa only [List.map_ofFn, Function.comp_apply, List.sum_ofFn, degree, gradeTuple,
    gradeOperator_pow] using
      (gradeOperator_prod n (List.ofFn fun i : Fin d => (m i, T.operator i ^ m i)))

private def gradeConst (n : ℕ) (x : E) : Grades n E := fun _ => x

omit [InnerProductSpace ℂ E] in
private theorem gradeConst_norm_sq (n : ℕ) (x : E) :
    ‖gradeConst n x‖ ^ 2 = n * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [gradeConst, nsmul_eq_mul]

omit [InnerProductSpace ℂ E] in
private theorem gradeConst_norm (n : ℕ) (x : E) (hx : ‖x‖ = 1) :
    ‖gradeConst n x‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), gradeConst_norm_sq, hx, one_pow, mul_one]

private theorem card_grades (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => i.val + k < n).card = n - k := by
  by_cases hk : k = 0
  · subst k
    simp [Fin.isLt]
  · by_cases h : k < n
    · have hsub : n - k < n := by omega
      have heq : (Finset.univ.filter fun i : Fin n => i.val + k < n) =
          Finset.Iio (⟨n - k, hsub⟩ : Fin n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        omega
      rw [heq, Fin.card_Iio]
    · have heq : (Finset.univ.filter fun i : Fin n => i.val + k < n) = ∅ := by
        ext i
        constructor
        · intro hi
          have hki : i.val + k < n := (Finset.mem_filter.mp hi).2
          omega
        · exact fun hi => False.elim (Finset.not_mem_empty i hi)
      rw [heq, Finset.card_empty, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

private theorem gradeOperator_const_inner (n k : ℕ) (A : Operator E) (x y : E) :
    ⟪gradeConst n y, gradeOperator n k A (gradeConst n x)⟫_ℂ =
      (↑(n - k : ℕ) : ℂ) * ⟪y, A x⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [gradeOperator_apply, gradeConst]
  trans ∑ i : Fin n, if i.val + k < n then ⟪y, A x⟫_ℂ else 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + k < n <;> simp [h]
  · rw [← Finset.sum_filter, Finset.sum_const, card_grades, nsmul_eq_mul]

/-- The constant-grade corner divided by the number of grades. -/
noncomputable def fejerCorner {d : ℕ} (n : ℕ) (p : Polynomial d)
    (T : ContractionTuple d E) (x y : E) : ℂ :=
  (n : ℂ)⁻¹ * ⟪gradeConst n y, evaluate p (gradeTuple n T) (gradeConst n x)⟫_ℂ

/-- The degree-k monomial corner has exact weight (n-k)/n, with truncated subtraction. -/
theorem fejerCorner_formula {d : ℕ} (n : ℕ) (p : Polynomial d)
    (T : ContractionTuple d E) (x y : E) :
    fejerCorner n p T x y = p.sum fun m c =>
      ((↑(n - degree m : ℕ) : ℂ) / n) *
        (c * ⟪y, (List.ofFn fun i => T.operator i ^ m i).prod x⟫_ℂ) := by
  classical
  simp only [fejerCorner, evaluate, MvPolynomial.sum_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right, gradeTuple_monomial,
    gradeOperator_const_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [div_eq_mul_inv]
  ring

theorem fejerCorner_norm_le {d : ℕ} {n : ℕ} (hn : 0 < n) (p : Polynomial d)
    (T : ContractionTuple d E) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖fejerCorner n p T x y‖ ≤ ‖evaluate p (gradeTuple n T)‖ := by
  let A := evaluate p (gradeTuple n T)
  have hS : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [fejerCorner, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n : ℝ)⁻¹ * (‖gradeConst n y‖ * ‖A (gradeConst n x)‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _ (𝕜 := ℂ)) (inv_nonneg.mpr hnR.le)
    _ ≤ (n : ℝ)⁻¹ * (‖gradeConst n y‖ * (‖A‖ * ‖gradeConst n x‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) (inv_nonneg.mpr hnR.le)
    _ = _ := by
      rw [gradeConst_norm n y hy, gradeConst_norm n x hx]
      calc
        _ = (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) ^ 2 * ‖A‖ := by ring
        _ = ‖A‖ := by rw [hS, inv_mul_cancel₀ hnR.ne', one_mul]

end Tridisk.FiniteMoments
