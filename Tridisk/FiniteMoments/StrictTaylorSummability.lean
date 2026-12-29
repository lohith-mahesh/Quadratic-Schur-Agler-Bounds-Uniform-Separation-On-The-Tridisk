import Tridisk.FiniteMoments.StrictFejerSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cauchy bounds imply strict operator summability

The scalar input is a family of coefficient bounds on concentric polydisks.
The degree-k support has at most (k+1)^d terms, so evaluating at a tuple of
radius r inside a scalar radius s yields a polynomial times geometric bound.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal NNReal

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The coefficient bound furnished by the scalar Cauchy estimates on every
strictly interior concentric polydisk. -/
def HasRadialCoefficientBounds (p : ℕ → Polynomial d) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ) (m : Fin d →₀ ℕ), ‖(p k).coeff m‖ ≤ C / s ^ k

theorem hasRadialCoefficientBounds_of_mul (p : ℕ → Polynomial d)
    (h : ∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ) (m : Fin d →₀ ℕ), ‖(p k).coeff m‖ * s ^ k ≤ C) :
    HasRadialCoefficientBounds p := by
  intro s hs hs'
  obtain ⟨C, hC, hbound⟩ := h s hs hs'
  exact ⟨C, hC, fun k m => (le_div_iff₀ (pow_pos hs k)).mpr (hbound k m)⟩

private theorem support_degree {p : Polynomial d} {k : ℕ} (hp : p.IsHomogeneous k)
    {m : Fin d →₀ ℕ} (hm : m ∈ p.support) : degree (m : Exponent d) = k := by
  have h : m.degree = k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero hn)
  rw [← h, degree, Finsupp.degree]
  exact (Finsupp.sum_fintype m (fun _ v => v) (fun _ => rfl)).symm

private theorem homogeneous_support_card {p : Polynomial d} {k : ℕ}
    (hp : p.IsHomogeneous k) : p.support.card ≤ (k + 1) ^ d := by
  classical
  let e (m : p.support) (i : Fin d) : Fin (k + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (by
      rw [← support_degree hp m.property]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (m.val j)) (Finset.mem_univ i))⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun h i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e he

private theorem monomial_operator_bound (T : ContractionTuple d E) {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ i, ‖T.operator i‖ ≤ r) (m : Fin d →₀ ℕ) :
    ‖(List.ofFn fun i => T.operator i ^ m i).prod‖ ≤ r ^ degree m := by
  have hpow (i : Fin d) : ‖T.operator i ^ m i‖ ≤ r ^ m i := by
    by_cases hi : m i = 0
    · simpa only [hi, pow_zero] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hi)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hT i) _)
  have hprod (l : List (Fin d)) :
      ‖(l.map fun i => T.operator i ^ m i).prod‖ ≤ (l.map fun i => r ^ m i).prod := by
    induction l with
    | nil => exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_mul (hpow i) ih (norm_nonneg _) (pow_nonneg hr _))
  have h := hprod (List.finRange d)
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.prod_ofFn, Finset.prod_pow_eq_pow_sum] at h
  exact h

theorem homogeneous_monomial_norm_sum_cauchy_bound {p : Polynomial d} {k : ℕ}
    (hp : p.IsHomogeneous k) (T : ContractionTuple d E)
    {r s C : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T.operator i‖ ≤ r)
    (hcoeff : ∀ m, ‖p.coeff m‖ ≤ C / s ^ k) :
    (∑ m ∈ p.support, ‖p.coeff m • (List.ofFn fun i => T.operator i ^ m i).prod‖) ≤
      (k + 1 : ℝ) ^ d * (C * (r / s) ^ k) := by
  classical
  calc
    _ ≤ ∑ _m ∈ p.support, C * (r / s) ^ k := by
      refine Finset.sum_le_sum fun m hm => ?_
      refine (norm_smul_le (p.coeff m) (List.ofFn fun i => T.operator i ^ m i).prod).trans ?_
      have hmon := monomial_operator_bound T hr hT m
      rw [support_degree hp hm] at hmon
      calc
        _ ≤ (C / s ^ k) * r ^ k :=
          mul_le_mul (hcoeff m) hmon (norm_nonneg _) (div_nonneg hC (pow_nonneg hs.le _))
        _ = _ := by rw [div_pow]; ring
    _ = (p.support.card : ℝ) * (C * (r / s) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_support_card hp)
      (mul_nonneg hC (pow_nonneg (div_nonneg hr hs.le) _))

theorem homogeneous_evaluation_cauchy_bound {p : Polynomial d} {k : ℕ}
    (hp : p.IsHomogeneous k) (T : ContractionTuple d E)
    {r s C : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T.operator i‖ ≤ r)
    (hcoeff : ∀ m, ‖p.coeff m‖ ≤ C / s ^ k) :
    ‖evaluate p T‖ ≤ (k + 1 : ℝ) ^ d * (C * (r / s) ^ k) := by
  classical
  rw [evaluate, MvPolynomial.sum_def]
  exact (norm_sum_le _ _).trans
    (homogeneous_monomial_norm_sum_cauchy_bound hp T hr hs hC hT hcoeff)

theorem strict_tuple_radius (T : ContractionTuple d E)
    (hT : ∀ i, ‖T.operator i‖ < 1) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖T.operator i‖ ≤ r := by
  let a : ℝ≥0 := Finset.univ.sup fun i => ‖T.operator i‖₊
  have ha : a < 1 := by
    apply (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 by exact zero_lt_one)).mpr
    intro i _
    exact_mod_cast hT i
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  let r := ((a : ℝ) + 1) / 2
  refine ⟨r, by dsimp [r]; positivity, by dsimp [r]; linarith, fun i => ?_⟩
  have hi : ‖T.operator i‖₊ ≤ a :=
    Finset.le_sup (f := fun j : Fin d => ‖T.operator j‖₊) (Finset.mem_univ i)
  have hi' : ‖T.operator i‖ ≤ (a : ℝ) := by exact_mod_cast hi
  dsimp [r]
  linarith

private theorem summable_cauchy_majorant (d : ℕ) {q C : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable fun k : ℕ => (k + 1 : ℝ) ^ d * (C * q ^ k) := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ d * q ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have hs' := (hs.comp_injective Nat.succ_injective).mul_left (C / q)
  convert hs' using 2 with k
  simp only [Function.comp_apply, Nat.cast_succ, pow_succ, div_eq_mul_inv]
  field_simp
  ring

/-- The sum of the norms of the individual monomial terms is finite,
not only the sum of the norms of the combined homogeneous blocks. -/
theorem strict_monomial_norm_sum_summable (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (hC : HasRadialCoefficientBounds p)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    Summable (fun k => ∑ m ∈ (p k).support,
      ‖(p k).coeff m • (List.ofFn fun i => T.operator i ^ m i).prod‖) := by
  obtain ⟨r, hr, hr', hTr⟩ := strict_tuple_radius T hT
  let s := (r + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hs' : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  obtain ⟨C, hC₀, hcoeff⟩ := hC s hs hs'
  exact Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun k => homogeneous_monomial_norm_sum_cauchy_bound (hp k) T hr.le hs hC₀ hTr (hcoeff k))
    (summable_cauchy_majorant d (div_pos hr hs) ((div_lt_one hs).mpr hrs))

theorem strict_evaluation_norm_summable (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (hC : HasRadialCoefficientBounds p)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    Summable fun k => ‖evaluate (p k) T‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    unfold evaluate
    rw [MvPolynomial.sum_def]
    exact norm_sum_le _ _) (strict_monomial_norm_sum_summable p hp hC T hT)

theorem strict_evaluation_hasSum [CompleteSpace E] (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (hC : HasRadialCoefficientBounds p)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    HasSum (fun k => evaluate (p k) T) (∑' k, evaluate (p k) T) :=
  (strict_evaluation_norm_summable p hp hC T hT).of_norm.hasSum

/-- The Taylor-block norm on all strict tuples, with no summability restriction
in the test class. Under radial coefficient bounds each series is summable. -/
noncomputable def strictTaylorBlockNorm (p : ℕ → Polynomial d) : ℝ≥0∞ :=
  sSup {r | ∃ (E : Type) (g : NormedAddCommGroup E),
    letI := g
    ∃ (h : InnerProductSpace ℂ E),
      letI := h
      ∃ (_ : CompleteSpace E) (T : ContractionTuple d E),
        (∀ i, ‖T.operator i‖ < 1) ∧ r = ENNReal.ofReal ‖∑' k, evaluate (p k) T‖}

theorem evaluation_le_strictTaylorBlockNorm [CompleteSpace E] (p : ℕ → Polynomial d)
    (T : ContractionTuple d E) (hT : ∀ i, ‖T.operator i‖ < 1) :
    ENNReal.ofReal ‖∑' n, evaluate (p n) T‖ ≤ strictTaylorBlockNorm p :=
  le_sSup ⟨E, inferInstance, inferInstance, inferInstance, T, hT, rfl⟩

theorem strictTaylorBlockNorm_eq_iSup_finiteCoefficientTest (p : ℕ → Polynomial d)
    (hp : ∀ k, (p k).IsHomogeneous k) (hC : HasRadialCoefficientBounds p) :
    strictTaylorBlockNorm p =
      ⨆ N, finiteCoefficientTest N (homogeneousCutoff (N + 1) p) := by
  rw [← strictSummableSeriesSchurAglerNorm_eq_iSup p hp]
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨E, g, h, hc, T, hT, rfl⟩
    letI := g
    letI := h
    letI := hc
    exact le_sSup ⟨E, g, h, hc, T, hT, strict_evaluation_norm_summable p hp hC T hT, rfl⟩
  · apply sSup_le
    rintro _ ⟨E, g, h, hc, T, hT, _, rfl⟩
    exact le_sSup ⟨E, g, h, hc, T, hT, rfl⟩

theorem exists_finiteCoefficientTest_gt_of_strictTaylorBlockNorm
    (p : ℕ → Polynomial d) (hp : ∀ k, (p k).IsHomogeneous k)
    (hC : HasRadialCoefficientBounds p) {c : ℝ≥0∞} (hc : c < strictTaylorBlockNorm p) :
    ∃ N, c < finiteCoefficientTest N (homogeneousCutoff (N + 1) p) := by
  rw [strictTaylorBlockNorm_eq_iSup_finiteCoefficientTest p hp hC] at hc
  by_contra! hn
  exact (not_le_of_gt hc) (iSup_le hn)

end Tridisk.FiniteMoments
