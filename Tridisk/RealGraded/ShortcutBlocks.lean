import Tridisk.Foundations.QuadraticRealization
import Mathlib.Algebra.QuadraticDiscriminant

/-! The defect of the two successive blocks controls an additional shortcut
from the input endpoint to the output endpoint. -/

namespace Tridisk.RealGraded

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

noncomputable def shortcutBlock (u v : ι → ℂ) (b : ℂ) : Operator (ThreeGradeSpace ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 _).symm fun
        | none => 0
        | some none => b * x none + ∑ j, v j * x (some (some j))
        | some (some j) => u j * x none
      map_add' := by
        intro x y
        ext1 i
        rcases i with _ | (_ | i) <;>
          simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_add_add_comm]
      map_smul' := by
        intro c x
        ext1 i
        rcases i with _ | (_ | i) <;>
          simp [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm,
            mul_add] }

@[simp] theorem shortcutBlock_apply_input (u v : ι → ℂ) (b : ℂ) (x : ThreeGradeSpace ι) :
    shortcutBlock u v b x none = 0 := rfl

@[simp] theorem shortcutBlock_apply_output (u v : ι → ℂ) (b : ℂ) (x : ThreeGradeSpace ι) :
    shortcutBlock u v b x (some none) = b * x none + ∑ j, v j * x (some (some j)) := rfl

@[simp] theorem shortcutBlock_apply_middle (u v : ι → ℂ) (b : ℂ)
    (x : ThreeGradeSpace ι) (j : ι) :
    shortcutBlock u v b x (some (some j)) = u j * x none := rfl

theorem shortcutBlock_mul (u v x y : ι → ℂ) (a b : ℂ) :
    shortcutBlock u v a * shortcutBlock x y b = (∑ k, v k * x k) • threeGradeCorner := by
  classical
  ext1 w
  ext1 i
  rcases i with _ | (_ | i) <;>
    simp [threeGradeCorner, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul,
      ContinuousLinearMap.mul_apply, mul_assoc, Finset.sum_mul]

private theorem shortcutBlock_test (u v : ι → ℂ) (b : ℂ)
    (h : ‖shortcutBlock u v b‖ ≤ 1) (a t : ℂ) :
    let U := ∑ j, ‖u j‖ ^ 2
    let V := ∑ j, ‖v j‖ ^ 2
    ‖b * a + t * (V : ℂ)‖ ^ 2 + U * ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖t‖ ^ 2 * V := by
  classical
  let x : ThreeGradeSpace ι := (WithLp.equiv 2 _).symm fun
    | none => a
    | some none => 0
    | some (some j) => t * conj (v j)
  have hx : ‖shortcutBlock u v b x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖shortcutBlock u v b‖ * ‖x‖ := (shortcutBlock u v b).le_opNorm x
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hs
  simp only [Fintype.sum_option, shortcutBlock_apply_input, shortcutBlock_apply_output,
    shortcutBlock_apply_middle, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  have hsum : (∑ i, v i * x (some (some i))) = t * ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change v i * (t * conj (v i)) = _
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hmid (i : ι) : ‖x (some (some i))‖ ^ 2 = ‖t‖ ^ 2 * ‖v i‖ ^ 2 := by
    change ‖t * conj (v i)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_conj]
  simp only [hsum, norm_mul, mul_pow, hmid, ← Finset.sum_mul, ← Finset.mul_sum,
    show x none = a from rfl, show x (some none) = 0 from rfl,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  exact hs

/-- The norm test on two input directions implies the two-defect estimate. -/
theorem shortcutDefect_of_test (U V : ℝ) (b : ℂ) (hV₀ : 0 ≤ V)
    (htest : ∀ a t : ℂ,
      ‖b * a + t * (V : ℂ)‖ ^ 2 + U * ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖t‖ ^ 2 * V) :
    U ≤ 1 ∧ V ≤ 1 ∧ ‖b‖ ^ 2 ≤ (1 - U) * (1 - V) := by
  have hinput : ‖b‖ ^ 2 + U ≤ 1 := by
    simpa using htest 1 0
  have hU : U ≤ 1 := by nlinarith only [hinput, sq_nonneg ‖b‖]
  have hV : V ≤ 1 := by
    have ht := htest 0 1
    change ‖b * 0 + 1 * (V : ℂ)‖ ^ 2 + U * ‖(0 : ℂ)‖ ^ 2 ≤
      ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 * V at ht
    simp only [mul_zero, one_mul, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV₀] at ht
    nlinarith only [ht, sq_nonneg (V - 1), hV₀,
      mul_nonneg hV₀ (sq_nonneg (V - 1))]
  refine ⟨hU, hV, ?_⟩
  by_cases hVzero : V = 0
  · rw [hVzero]
    linarith only [hinput]
  by_cases hbzero : b = 0
  · simp [hbzero, mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hV)]
  have hquad (s : ℝ) : 0 ≤
      (V * (1 - V) * ‖b‖ ^ 2) * (s*s) - (2 * V * ‖b‖ ^ 2) * s + (1 - U - ‖b‖ ^ 2) := by
    have ht := htest 1 ((s : ℂ) * b)
    change ‖b * 1 + (s : ℂ) * b * (V : ℂ)‖ ^ 2 + U * ‖(1 : ℂ)‖ ^ 2 ≤
      ‖(1 : ℂ)‖ ^ 2 + ‖(s : ℂ) * b‖ ^ 2 * V at ht
    have he : b * 1 + (s : ℂ) * b * (V : ℂ) = ((1 + s * V : ℝ) : ℂ) * b := by
      push_cast
      ring
    rw [he] at ht
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_one,
      one_pow, mul_one] at ht
    nlinarith only [ht]
  have hd := discrim_le_zero (a := V * (1 - V) * ‖b‖ ^ 2) (b := -(2 * V * ‖b‖ ^ 2))
    (c := 1 - U - ‖b‖ ^ 2) (fun s => by simpa only [sub_eq_add_neg, neg_mul] using hquad s)
  rw [discrim] at hd
  have hfactor : (-(2 * V * ‖b‖ ^ 2)) ^ 2 -
      4 * (V * (1 - V) * ‖b‖ ^ 2) * (1 - U - ‖b‖ ^ 2) =
      (4 * V * ‖b‖ ^ 2) * (‖b‖ ^ 2 - (1 - U) * (1 - V)) := by ring
  rw [hfactor] at hd
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hd
    (mul_pos (by linarith only [lt_of_le_of_ne hV₀ (Ne.symm hVzero)])
      (sq_pos_of_pos (norm_pos_iff.mpr hbzero))))

theorem shortcutBlock_defect (u v : ι → ℂ) (b : ℂ) (h : ‖shortcutBlock u v b‖ ≤ 1) :
    let U := ∑ j, ‖u j‖ ^ 2
    let V := ∑ j, ‖v j‖ ^ 2
    U ≤ 1 ∧ V ≤ 1 ∧ ‖b‖ ^ 2 ≤ (1 - U) * (1 - V) := by
  intro U V
  exact shortcutDefect_of_test U V b
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (shortcutBlock_test u v b h)

theorem shortcutBlock_slack (u v : ι → ℂ) (b : ℂ) (h : ‖shortcutBlock u v b‖ ≤ 1) :
    let U := ∑ j, ‖u j‖ ^ 2
    let V := ∑ j, ‖v j‖ ^ 2
    (U + V) / 2 ≤ 1 ∧ ‖b‖ ≤ 1 - (U + V) / 2 := by
  intro U V
  obtain ⟨hU, hV, hsq⟩ := shortcutBlock_defect u v b h
  change U ≤ 1 at hU
  change V ≤ 1 at hV
  change ‖b‖ ^ 2 ≤ (1 - U) * (1 - V) at hsq
  have hr : (U + V) / 2 ≤ 1 := by linarith only [hU, hV]
  exact ⟨hr, (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr hr)).mp (by
    nlinarith only [hsq, sq_nonneg (U - V)])⟩

end Tridisk.RealGraded
