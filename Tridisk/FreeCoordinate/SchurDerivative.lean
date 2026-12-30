import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix
import Mathlib.Tactic

/-! An invertible derivative of the vanishing two-by-two Schur block
certifies full rank off the base point along the equal-height curve. -/

namespace Tridisk.FreeCoordinate

open Matrix Filter
open scoped Topology

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private theorem continuous_det_two : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det := by
  simp only [Matrix.det_fin_two]
  fun_prop

theorem eventually_det_ne_zero_of_schur_derivative
    (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {S' : Matrix (Fin 2) (Fin 2) ℝ}
    (h₀ : S 0 = 0) (hS : HasDerivAt S S' 0) (hS' : S'.det ≠ 0) :
    ∀ᶠ t in 𝓝[≠] 0, (S t).det ≠ 0 := by
  have hlimit : Tendsto (fun t : ℝ => t⁻¹ • S t) (𝓝[≠] 0) (𝓝 S') := by
    have hh : Tendsto (fun t : ℝ => t⁻¹ • (S (0+t)-S 0)) (𝓝[≠] 0) (𝓝 S') :=
      (hasDerivAt_iff_tendsto_slope_zero (f := S) (f' := S') (x := 0)).mp hS
    simpa only [zero_add,h₀,sub_zero] using hh
  have hd := (continuous_det_two.tendsto S').comp hlimit
  filter_upwards [hd.eventually_ne hS'] with t ht
  intro h
  exact ht (by rw [Function.comp_apply, Matrix.det_smul, h, mul_zero])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def contactSchurBlock
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι (Fin 2) ℝ)
    (C : ℝ → Matrix (Fin 2) ι ℝ) (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := D t - C t * (A t)⁻¹ * B t

theorem eventually_contact_det_ne_zero
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι (Fin 2) ℝ)
    (C : ℝ → Matrix (Fin 2) ι ℝ) (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {S' : Matrix (Fin 2) (Fin 2) ℝ}
    (hAc : ContinuousAt (fun t => (A t).det) 0) (hA : (A 0).det ≠ 0)
    (h₀ : contactSchurBlock A B C D 0 = 0)
    (hS : HasDerivAt (contactSchurBlock A B C D) S' 0) (hS' : S'.det ≠ 0) :
    ∀ᶠ t in 𝓝[≠] 0, (Matrix.fromBlocks (A t) (B t) (C t) (D t)).det ≠ 0 := by
  have hAn : ∀ᶠ t in 𝓝[≠] 0, (A t).det ≠ 0 :=
    (hAc.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hA
  filter_upwards [hAn, eventually_det_ne_zero_of_schur_derivative _ h₀ hS hS'] with t ht hs
  letI : Invertible (A t) := Matrix.invertibleOfIsUnitDet (A t) (isUnit_iff_ne_zero.mpr ht)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  exact mul_ne_zero ht hs

end Tridisk.FreeCoordinate
