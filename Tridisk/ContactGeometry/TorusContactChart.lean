import Tridisk.Foundations.TorusMaximum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular charts on the relative boundary and conversion of quadratic
estimates in angles to local bounds on the torus. -/

namespace Tridisk.ContactGeometry

open Complex Filter Set
open scoped Topology

/-- Multiplicative angle coordinates centered at a torus point. -/
noncomputable def torusAngularChart (z : Torus 3) (x : Fin 3 → ℝ) : Torus 3 :=
  ⟨fun i => z.val i * exp ((x i : ℂ)*I), fun i => by
    rw [norm_mul, z.property i, norm_exp_ofReal_mul_I, mul_one]⟩

@[simp] theorem torusAngularChart_zero (z : Torus 3) :
    torusAngularChart z 0=z := by
  apply Subtype.ext
  funext i
  simp [torusAngularChart]

noncomputable def torusAngularDisplacement (z y : Torus 3) (i : Fin 3) : ℝ :=
  arg (y.val i / z.val i)

@[simp] theorem torusAngularDisplacement_self (z : Torus 3) :
    torusAngularDisplacement z z=0 := by
  funext i
  have h : z.val i≠0 := by
    have := z.property i
    intro hz
    simp [hz] at this
  simp [torusAngularDisplacement,h]

@[simp] theorem torusAngularChart_displacement (z y : Torus 3) :
    torusAngularChart z (torusAngularDisplacement z y)=y := by
  apply Subtype.ext
  funext i
  have hz : z.val i≠0 := by
    have := z.property i
    intro h
    simp [h] at this
  have hn : ‖y.val i/z.val i‖=1 := by rw [norm_div,y.property i,z.property i,div_one]
  have H := Complex.norm_mul_exp_arg_mul_I (y.val i/z.val i)
  rw [hn, Complex.ofReal_one, one_mul] at H
  change z.val i * exp ((arg (y.val i/z.val i):ℂ)*I)=y.val i
  rw [H,mul_div_cancel₀ _ hz]

theorem continuousAt_torusAngularDisplacement (z : Torus 3) :
    ContinuousAt (torusAngularDisplacement z) z := by
  apply continuousAt_pi.mpr
  intro i
  have hz : z.val i≠0 := by
    have := z.property i
    intro h
    simp [h] at this
  have hf : Continuous (fun y : Torus 3 => y.val i/z.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).div_const _
  have ha : ContinuousAt arg (z.val i / z.val i) := by
    rw [div_self hz]
    apply Complex.continuousAt_arg
    exact Or.inl (by norm_num)
  exact ContinuousAt.comp (f := fun y : Torus 3 => y.val i/z.val i) ha hf.continuousAt

/-- A quadratic lower slack bound and quadratic upper cost bound in angular
coordinates imply the local domination used in the contact-count argument. -/
theorem angular_bounds_imply_local_domination (z : Torus 3) (s g : Torus 3 → ℝ)
    (hs : ∃ c : ℝ, 0<c ∧ ∀ᶠ v in 𝓝 (0 : Fin 3 → ℝ), c*‖v‖^2≤s (torusAngularChart z v))
    (hg : ∃ C : ℝ, 0≤C ∧ ∀ᶠ v in 𝓝 (0 : Fin 3 → ℝ), g (torusAngularChart z v)≤C*‖v‖^2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ y in 𝓝 z, g y≤C*s y := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨C,hC,hg⟩ := hg
  have hT : Tendsto (torusAngularDisplacement z) (𝓝 z) (𝓝 0) := by
    simpa [ContinuousAt] using continuousAt_torusAngularDisplacement z
  refine ⟨(C+1)/c,div_pos (by positivity) hc,?_⟩
  filter_upwards [hT.eventually hs,hT.eventually hg] with y hsy hgy
  simp only [torusAngularChart_displacement] at hsy hgy
  refine hgy.trans ?_
  calc
    C*‖torusAngularDisplacement z y‖^2 ≤
      (C+1)*‖torusAngularDisplacement z y‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ((C+1)/c)*(c*‖torusAngularDisplacement z y‖^2) := by field_simp; ring
    _ ≤ ((C+1)/c)*s y := mul_le_mul_of_nonneg_left hsy (by positivity)

end Tridisk.ContactGeometry
