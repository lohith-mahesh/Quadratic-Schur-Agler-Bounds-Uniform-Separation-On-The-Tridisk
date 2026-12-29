import Tridisk.Homogeneous.BalancedAngleBounds
import Tridisk.Certificates.BalancedPlaneCayley
import Mathlib.Algebra.Ring.Periodic

/-! Permuting the three torus coordinates folds a real plane angle into
the interval between zero and π/6, without exchanging the two weights. -/

namespace Tridisk.Certificates.BalancedPlane

open Real

noncomputable def planeU (z : Fin 3 → ℂ) : ℂ :=
  (Real.sqrt (1/6) : ℂ)*(2*z 0-(z 1+z 2))

noncomputable def planeV (z : Fin 3 → ℂ) : ℂ :=
  (Real.sqrt (1/2) : ℂ)*(z 1-z 2)

noncomputable def planeForm (θ : ℝ) (ν l : ℂ) (z : Fin 3 → ℂ) : ℂ :=
  (1/3 : ℂ) * (((cos θ : ℂ)*planeU z+(sin θ : ℂ)*planeV z)^2 +
    ν * (-((sin θ : ℂ)*planeU z)+(cos θ : ℂ)*planeV z)^2) + l * V z

private def cycle (z : Torus 3) : Torus 3 :=
  ⟨![z.val 1,z.val 2,z.val 0], fun i => by
    fin_cases i
    · exact z.property 1
    · exact z.property 2
    · exact z.property 0⟩

private def reflect (z : Torus 3) : Torus 3 :=
  ⟨![z.val 0,z.val 2,z.val 1], fun i => by
    fin_cases i
    · exact z.property 0
    · exact z.property 2
    · exact z.property 1⟩

private theorem cycle_three (z : Torus 3) : cycle (cycle (cycle z)) = z := by
  apply Subtype.ext
  funext j
  fin_cases j <;> rfl

private theorem reflect_two (z : Torus 3) : reflect (reflect z) = z := by
  apply Subtype.ext
  funext j
  fin_cases j <;> rfl

private theorem planeU_cycle (z : Torus 3) :
    planeU (cycle z).val = -(1/2 : ℂ)*planeU z.val +
      (Real.sqrt 3/2 : ℝ)*planeV z.val := by
  have h : (Real.sqrt 3/2)*Real.sqrt (1/2) = (3/2)*Real.sqrt (1/6) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
    have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 1/6 by norm_num)
    have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [mul_pow,mul_pow,div_pow,h₁,h₂,h₃]
    norm_num
  have hC := congrArg Complex.ofReal h
  push_cast at hC
  unfold planeU planeV
  change (Real.sqrt (1/6) : ℂ)*(2*z.val 1-(z.val 2+z.val 0)) = _
  push_cast
  ring_nf at hC ⊢
  linear_combination (z.val 2-z.val 1)*hC

private theorem planeV_cycle (z : Torus 3) :
    planeV (cycle z).val = -((Real.sqrt 3/2 : ℝ) : ℂ)*planeU z.val -
      (1/2 : ℂ)*planeV z.val := by
  have h : (Real.sqrt 3/2)*Real.sqrt (1/6) = (1/2)*Real.sqrt (1/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
    have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 1/6 by norm_num)
    have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [mul_pow,mul_pow,div_pow,h₁,h₂,h₃]
    norm_num
  have hC := congrArg Complex.ofReal h
  push_cast at hC
  unfold planeU planeV
  change (Real.sqrt (1/2) : ℂ)*(z.val 2-z.val 0) = _
  push_cast
  ring_nf at hC ⊢
  linear_combination (2*z.val 0-z.val 1-z.val 2)*hC

private theorem V_cycle (z : Torus 3) : V (cycle z).val = V z.val := by
  unfold V
  change (1/9 : ℂ)*(z.val 1+(z.val 2+z.val 0))^2 = _
  ring

private theorem planeForm_cycle (θ : ℝ) (ν l : ℂ) (z : Torus 3) :
    planeForm (θ+2*π/3) ν l z.val = planeForm θ ν l (cycle z).val := by
  have hc : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three] <;> ring
  have hs : sin (2*π/3) = √3/2 := by
    rw [show 2*π/3 = π-π/3 by ring, sin_pi_sub, sin_pi_div_three]
  rw [planeForm, planeForm, planeU_cycle, planeV_cycle, V_cycle, cos_add, sin_add, hc, hs]
  push_cast
  ring

private theorem planeForm_reflect (θ : ℝ) (ν l : ℂ) (z : Torus 3) :
    planeForm (-θ) ν l z.val = planeForm θ ν l (reflect z).val := by
  unfold planeForm
  rw [cos_neg, sin_neg]
  unfold planeU planeV V
  change _ = (1/3 : ℂ) * (((cos θ : ℂ) *
    ((Real.sqrt (1/6) : ℂ)*(2*z.val 0-(z.val 2+z.val 1))) +
    (sin θ : ℂ)*((Real.sqrt (1/2) : ℂ)*(z.val 2-z.val 1)))^2 +
    ν * (-((sin θ : ℂ)*((Real.sqrt (1/6) : ℂ)*(2*z.val 0-(z.val 2+z.val 1))))+
    (cos θ : ℂ)*((Real.sqrt (1/2) : ℂ)*(z.val 2-z.val 1)))^2) +
    l*((1/9 : ℂ)*(z.val 0 + (z.val 2+z.val 1))^2)
  push_cast
  ring

private def BoundedPlane (ν l : ℂ) (θ : ℝ) : Prop :=
  ∀ z : Torus 3, ‖planeForm θ ν l z.val‖ ≤ rho

private theorem BoundedPlane_period (ν l : ℂ) :
    Function.Periodic (BoundedPlane ν l) (π/3) := by
  have h₁ : Function.Periodic (BoundedPlane ν l) π := by
    intro θ
    have h (z : Torus 3) : planeForm (θ+π) ν l z.val = planeForm θ ν l z.val := by
      unfold planeForm
      rw [Real.cos_add_pi, Real.sin_add_pi]
      push_cast
      ring
    apply propext
    simp only [BoundedPlane, h]
  have h₂ : Function.Periodic (BoundedPlane ν l) (2*π/3) := by
    intro θ
    apply propext
    constructor
    · intro h z
      have hz := h (cycle (cycle z))
      rw [planeForm_cycle, cycle_three] at hz
      exact hz
    · intro h z
      rw [planeForm_cycle]
      exact h (cycle z)
  simpa only [show π - 2*π/3 = π/3 by ring] using h₁.sub_period h₂

/-- The same bound is valid at a representative in the canonical sector. -/
theorem balanced_bound_in_canonical_sector (θ : ℝ) (ν l : ℂ)
    (h : ∀ z : Torus 3, ‖planeForm θ ν l z.val‖ ≤ rho) :
    ∃ v ∈ Set.Icc 0 (π/6), ∀ z : Torus 3, ‖planeForm v ν l z.val‖ ≤ rho := by
  obtain ⟨v,k,hv,he|he⟩ := balanced_angle_representative θ
  · have hh := (BoundedPlane_period ν l).int_mul k v
    rw [← he] at hh
    refine ⟨v,hv,?_⟩
    change BoundedPlane ν l v
    exact hh ▸ h
  · have hh := (BoundedPlane_period ν l).int_mul k (-v)
    rw [← he] at hh
    have hneg : BoundedPlane ν l (-v) := hh ▸ h
    refine ⟨v,hv,fun z => ?_⟩
    have H := hneg (reflect z)
    rw [planeForm_reflect, reflect_two] at H
    exact H

end Tridisk.Certificates.BalancedPlane
