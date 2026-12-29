import Tridisk.FiniteMoments.SineWeights

/-! # Lifting commuting partial shifts on a finite Hilbert tower -/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace

variable {d N : ℕ} {H : Fin N → Type}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Grades are listed in reverse order so the shift sends coordinate i+1 to i. -/
structure PartialGradeShifts (d : ℕ) (H : Fin N → Type)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] where
  step (v : Fin d) (i : Fin N) (h : i.val + 1 < N) :
    H ⟨i.val + 1, h⟩ →L[ℂ] H i
  contractive (v i h) : ‖step v i h‖ ≤ 1
  commute (v w : Fin d) (i : Fin N) (h : i.val + 2 < N)
    (x : H ⟨i.val + 2, h⟩) :
    step v i (by omega) (step w ⟨i.val + 1, by omega⟩ h x) =
    step w i (by omega) (step v ⟨i.val + 1, by omega⟩ h x)

namespace PartialGradeShifts

abbrev Space (_ : PartialGradeShifts d H) := PiLp 2 H

noncomputable def rawShift (S : PartialGradeShifts d H) (v : Fin d) :
    S.Space →ₗ[ℂ] S.Space where
  toFun x := fun i => if h : i.val + 1 < N then S.step v i h (x ⟨i.val + 1, h⟩) else 0
  map_add' x y := by
    funext i
    by_cases h : i.val + 1 < N <;> simp [h, PiLp.add_apply]
  map_smul' c x := by
    funext i
    by_cases h : i.val + 1 < N <;> simp [h, PiLp.smul_apply]

@[simp] theorem rawShift_apply (S : PartialGradeShifts d H) (v : Fin d)
    (x : S.Space) (i : Fin N) :
    S.rawShift v x i = if h : i.val + 1 < N then S.step v i h (x ⟨i.val + 1, h⟩) else 0 :=
  rfl

theorem rawShift_norm_le (S : PartialGradeShifts d H) (v : Fin d) (x : S.Space) :
    ‖S.rawShift v x‖ ≤ ‖x‖ := by
  classical
  let I := Finset.univ.filter fun i : Fin N => i.val + 1 < N
  let e (i : Fin N) : Fin N := if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i
  have he : ∀ a ∈ I, ∀ b ∈ I, e a = e b → a = b := by
    intro a ha b hb hh
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    apply Fin.ext
    have hv := congrArg Fin.val hh
    simp [e, ha', hb'] at hv
    exact hv
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [← pow_two, ← pow_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i : Fin N, if i.val + 1 < N then ‖x (e i)‖ ^ 2 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rawShift_apply]
      by_cases h : i.val + 1 < N
      · rw [dif_pos h, if_pos h]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [show e i = ⟨i.val + 1, h⟩ by simp [e, h]]
        simpa only [one_mul] using
          (S.step v i h).le_of_opNorm_le (S.contractive v i h) (x ⟨i.val + 1, h⟩)
      · simp [h]
    _ = ∑ i ∈ I.image e, ‖x i‖ ^ 2 := by rw [← Finset.sum_filter, Finset.sum_image he]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

noncomputable def lift (S : PartialGradeShifts d H) (v : Fin d) : Operator S.Space :=
  (S.rawShift v).mkContinuous 1 (by simpa using S.rawShift_norm_le v)

@[simp] theorem lift_apply (S : PartialGradeShifts d H) (v : Fin d) (x : S.Space) (i : Fin N) :
    S.lift v x i = if h : i.val + 1 < N then S.step v i h (x ⟨i.val + 1, h⟩) else 0 := rfl

theorem lift_mul_apply_lt (S : PartialGradeShifts d H) (v w : Fin d) (x : S.Space)
    (i : Fin N) (h : i.val + 2 < N) :
    (S.lift v * S.lift w) x i =
      S.step v i (by omega) (S.step w ⟨i.val + 1, by omega⟩ h (x ⟨i.val + 2, h⟩)) := by
  simp only [ContinuousLinearMap.mul_apply, lift_apply, dif_pos (show i.val + 1 < N by omega)]
  rw [dif_pos h]

theorem lift_mul_apply_ge (S : PartialGradeShifts d H) (v w : Fin d) (x : S.Space)
    (i : Fin N) (h : N ≤ i.val + 2) :
    (S.lift v * S.lift w) x i = 0 := by
  simp only [ContinuousLinearMap.mul_apply, lift_apply]
  by_cases h₁ : i.val + 1 < N
  · rw [dif_pos h₁, dif_neg (show ¬ (i.val + 1 + 1 < N) by omega), map_zero]
  · rw [dif_neg h₁]

noncomputable def tuple (S : PartialGradeShifts d H) : ContractionTuple d S.Space where
  operator := S.lift
  contractive v := LinearMap.mkContinuous_norm_le _ zero_le_one _
  commutes v w := by
    ext x i
    by_cases h : i.val + 2 < N
    · rw [lift_mul_apply_lt _ _ _ _ _ h, lift_mul_apply_lt _ _ _ _ _ h, S.commute]
    · rw [lift_mul_apply_ge _ _ _ _ _ (by omega), lift_mul_apply_ge _ _ _ _ _ (by omega)]

/-- Words that do not fit between the bottom and top grades vanish. -/
theorem word_apply_zero (S : PartialGradeShifts d H) (w : List (Fin d)) (x : S.Space)
    (i : Fin N) (h : N ≤ i.val + w.length) :
    (w.map S.lift).prod x i = 0 := by
  induction w generalizing i with
  | nil => simp only [List.length_nil, Nat.add_zero] at h; omega
  | cons v w ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, lift_apply]
    by_cases h₁ : i.val + 1 < N
    · rw [dif_pos h₁, ih ⟨i.val + 1, h₁⟩ (by change N ≤ i.val + 1 + w.length; simp at h; omega), map_zero]
    · rw [dif_neg h₁]

theorem tuple_jointlyNilpotent (S : PartialGradeShifts d H) (hN : 0 < N) :
    JointlyNilpotent S.tuple (N - 1) := by
  intro w hw
  ext x i
  exact S.word_apply_zero w x i (by omega)

/-- A word acts on a single source coordinate, multiplying its scalar weight. -/
theorem word_apply_weights (S : PartialGradeShifts d H) (w : List (Fin d))
    (x : S.Space) (a : Fin N → ℂ) (i : Fin N) (h : i.val + w.length < N) :
    (w.map S.lift).prod (fun j => a j • x j : S.Space) i =
      a ⟨i.val + w.length, h⟩ • (w.map S.lift).prod x i := by
  induction w generalizing i with
  | nil => rfl
  | cons v w ih =>
    have h₁ : i.val + 1 < N := by simp at h; omega
    have h₂ : (⟨i.val + 1, h₁⟩ : Fin N).val + w.length < N := by
      change i.val + 1 + w.length < N
      simp at h
      omega
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, lift_apply, dif_pos h₁]
    rw [ih _ h₂, map_smul]
    have he : (⟨i.val + 1 + w.length, h₂⟩ : Fin N) = ⟨i.val + (v :: w).length, h⟩ :=
      Fin.ext (by simp; omega)
    rw [← he]

end PartialGradeShifts
end Tridisk.FiniteMoments
