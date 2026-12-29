import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! Varopoulos operators with any finite middle grade. -/

namespace Tridisk

/-- The indices are the input endpoint, the output endpoint, and one index for
each middle coordinate. -/
abbrev ThreeGradeSpace (ι : Type*) := EuclideanSpace ℂ (Option (Option ι))

section
variable {ι : Type*} [Fintype ι]

private noncomputable def varopoulosVector (u : ι → ℂ) (x : ThreeGradeSpace ι) :
    ThreeGradeSpace ι :=
  (WithLp.equiv 2 _).symm fun
    | none => 0
    | some none => ∑ i, u i * x (some (some i))
    | some (some i) => u i * x none

noncomputable def varopoulosFinite (u : ι → ℂ) : ThreeGradeSpace ι →L[ℂ] ThreeGradeSpace ι :=
  LinearMap.toContinuousLinearMap
    { toFun := varopoulosVector u
      map_add' := by
        intro x y
        ext1 i
        rcases i with _ | (_ | i) <;>
          simp [varopoulosVector, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext1 i
        rcases i with _ | (_ | i) <;>
          simp [varopoulosVector, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }

@[simp] theorem varopoulosFinite_apply_input (u : ι → ℂ) (x : ThreeGradeSpace ι) :
    varopoulosFinite u x none = 0 := rfl

@[simp] theorem varopoulosFinite_apply_output (u : ι → ℂ) (x : ThreeGradeSpace ι) :
    varopoulosFinite u x (some none) = ∑ i, u i * x (some (some i)) := rfl

@[simp] theorem varopoulosFinite_apply_middle (u : ι → ℂ) (x : ThreeGradeSpace ι) (i : ι) :
    varopoulosFinite u x (some (some i)) = u i * x none := rfl

theorem varopoulosFinite_norm_eq (u : ι → ℂ) :
    ‖varopoulosFinite u‖ = Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
  have hsum : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hsum]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_option, varopoulosFinite_apply_input, varopoulosFinite_apply_output,
      varopoulosFinite_apply_middle, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      norm_mul, mul_pow]
    have htri := norm_sum_le Finset.univ (fun i => u i * x (some (some i)))
    simp only [norm_mul] at htri
    have htriSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖u i‖) (fun i => ‖x (some (some i))‖)
    calc
      _ ≤ (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖x (some (some i))‖ ^ 2) +
          ∑ i, ‖u i‖ ^ 2 * ‖x none‖ ^ 2 := add_le_add_right (htriSq.trans hcs) _
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        nlinarith only [mul_nonneg hsum (sq_nonneg ‖x (some none)‖)]
  · classical
    let x : ThreeGradeSpace ι := EuclideanSpace.single none 1
    have h := (varopoulosFinite u).le_opNorm x
    rw [show ‖x‖ = 1 by simp [x], mul_one, EuclideanSpace.norm_eq] at h
    simpa [x, Fintype.sum_option] using h

theorem varopoulosFinite_norm_le_one (u : ι → ℂ) (h : ∑ i, ‖u i‖ ^ 2 ≤ 1) :
    ‖varopoulosFinite u‖ ≤ 1 := by
  rw [varopoulosFinite_norm_eq]
  simpa using Real.sqrt_le_sqrt h

@[simp] theorem varopoulosFinite_mul_apply_input (u v : ι → ℂ) (x : ThreeGradeSpace ι) :
    (varopoulosFinite u * varopoulosFinite v) x none = 0 := rfl

@[simp] theorem varopoulosFinite_mul_apply_output (u v : ι → ℂ) (x : ThreeGradeSpace ι) :
    (varopoulosFinite u * varopoulosFinite v) x (some none) =
      (∑ i, u i * v i) * x none := by
  simp [ContinuousLinearMap.mul_apply, ← mul_assoc, Finset.sum_mul]

@[simp] theorem varopoulosFinite_mul_apply_middle
    (u v : ι → ℂ) (x : ThreeGradeSpace ι) (i : ι) :
    (varopoulosFinite u * varopoulosFinite v) x (some (some i)) = 0 := by
  simp [ContinuousLinearMap.mul_apply]

theorem varopoulosFinite_commute (u v : ι → ℂ) :
    Commute (varopoulosFinite u) (varopoulosFinite v) := by
  show varopoulosFinite u * varopoulosFinite v = varopoulosFinite v * varopoulosFinite u
  ext1 x
  ext1 i
  rcases i with _ | (_ | i) <;> simp [mul_comm]

/-- All products of length three vanish, not merely cubes of individual operators. -/
theorem varopoulosFinite_triple (u v w : ι → ℂ) :
    varopoulosFinite u * varopoulosFinite v * varopoulosFinite w = 0 := by
  ext1 x
  ext1 i
  rw [ContinuousLinearMap.mul_apply]
  rcases i with _ | (_ | i) <;> simp


end

end Tridisk
