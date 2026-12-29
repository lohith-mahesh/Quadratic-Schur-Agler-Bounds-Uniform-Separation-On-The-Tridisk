import Tridisk.Foundations.Norms
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! A contractive left inverse that intertwines a dilation carries polynomial
operator bounds back to the original tuple. -/

namespace Tridisk

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem evaluate_intertwines (p : Polynomial d) (T : ContractionTuple d E)
    (V : ContractionTuple d F) (P : F →L[ℂ] E)
    (hP : ∀ i x, P (V.operator i x) = T.operator i (P x)) (x : F) :
    P (evaluate p V x) = evaluate p T (P x) := by
  classical
  have hp (i : Fin d) (n : ℕ) (y : F) :
      P ((V.operator i ^ n) y) = (T.operator i ^ n) (P y) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, hP, ih, pow_succ',
        ContinuousLinearMap.mul_apply]
  have hw (m : Fin d →₀ ℕ) (l : List (Fin d)) (y : F) :
      P ((l.map fun i => V.operator i ^ m i).prod y) =
        (l.map fun i => T.operator i ^ m i).prod (P y) := by
    induction l generalizing y with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]
      rw [hp, ih]
  simp only [evaluate, MvPolynomial.sum_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_sum, map_smul, List.ofFn_eq_map]
  exact Finset.sum_congr rfl fun m _ => congrArg (fun v => p.coeff m • v) (hw m _ x)

theorem norm_evaluate_le_of_intertwining (p : Polynomial d) (T : ContractionTuple d E)
    (V : ContractionTuple d F) (P : F →L[ℂ] E) (J : E →L[ℂ] F)
    (hP : ∀ i x, P (V.operator i x) = T.operator i (P x))
    (hPJ : Function.LeftInverse P J) (hp : ‖P‖ ≤ 1) (hj : ‖J‖ ≤ 1) :
    ‖evaluate p T‖ ≤ ‖evaluate p V‖ := by
  have he : evaluate p T = P.comp ((evaluate p V).comp J) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, evaluate_intertwines p T V P hP, hPJ x]
  rw [he]
  calc
    _ ≤ ‖P‖ * ‖(evaluate p V).comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖P‖ * (‖evaluate p V‖ * ‖J‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖evaluate p V‖ :=
      mul_le_of_le_one_left (by positivity) hp |>.trans
        (mul_le_of_le_one_right (norm_nonneg _) hj)


/-- First-coordinate map of the Hilbert direct sum. -/
noncomputable def hilbertFirst : WithLp 2 (E × F) →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E F).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

/-- First-coordinate inclusion into the Hilbert direct sum. -/
noncomputable def hilbertFirstInclusion : E →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E F)

@[simp] theorem hilbertFirst_apply (x : WithLp 2 (E × F)) : hilbertFirst x = x.fst := rfl

@[simp] theorem hilbertFirstInclusion_fst (x : E) :
    (hilbertFirstInclusion (F := F) x).fst = x := rfl

@[simp] theorem hilbertFirstInclusion_snd (x : E) :
    (hilbertFirstInclusion (F := F) x).snd = 0 := rfl

theorem hilbertFirst_norm_le_one : ‖(hilbertFirst : WithLp 2 (E × F) →L[ℂ] E)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound
    (hilbertFirst : WithLp 2 (E × F) →L[ℂ] E) zero_le_one ?_
  intro x
  rw [hilbertFirst_apply, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem hilbertFirstInclusion_norm_le_one :
    ‖(hilbertFirstInclusion : E →L[ℂ] WithLp 2 (E × F))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound
    (hilbertFirstInclusion : E →L[ℂ] WithLp 2 (E × F)) zero_le_one ?_
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [WithLp.prod_norm_sq_eq_of_L2]

theorem hilbertFirst_leftInverse :
    Function.LeftInverse (hilbertFirst : WithLp 2 (E × F) →L[ℂ] E) hilbertFirstInclusion :=
  fun _ => rfl

end Tridisk
