import Tridisk.FreeCoordinate.FlatPatchCharts
import Tridisk.FreeCoordinate.FlatRatio
import Tridisk.Foundations.TorusMaximum

/-! The exact scalar norm and the strict free-coordinate ratio follow if
the exterior Cayley chart certificate is supplied. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ENNReal
open Certificates.BernsteinCube

private theorem flat_free_eval_torus (z : Fin 4 → ℂ) (h₀ : z 0 ≠ 0) :
    MvPolynomial.eval z (freeFamily (flatParameter : ℝ)) =
      z 0 ^ 2 * (pinnedValue flatIntegerCoefficients (z 1/z 0) (z 2/z 0) (z 3/z 0) /
        (1000*21972823)) := by
  unfold flatIntegerCoefficients
  rw [eval_freeFamily,pinned_flat_sample]
  have h₁ := mul_div_cancel₀ (z 1) h₀
  have h₂ := mul_div_cancel₀ (z 2) h₀
  have h₃ := mul_div_cancel₀ (z 3) h₀
  generalize z 1/z 0 = a at h₁ ⊢
  generalize z 2/z 0 = b at h₂ ⊢
  generalize z 3/z 0 = c at h₃ ⊢
  rw [← h₁,← h₂,← h₃]
  unfold flatParameter
  push_cast
  ring

theorem flat_free_scalar_eq_of_torus_bound
    (hbound : ∀ x y z : ℂ, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖pinnedValue flatIntegerCoefficients x y z‖ ≤ (flatScaledValue : ℝ)) :
    polydiskNorm (freeFamily (flatParameter : ℝ)) =
      ENNReal.ofReal ((978+(flatParameter : ℝ))/1000) := by
  rw [polydiskNorm_eq_torusNorm]
  apply le_antisymm
  · obtain ⟨z, hz⟩ := exists_torus_norming_point (freeFamily (flatParameter : ℝ))
    have h₀ : z.val 0 ≠ 0 := by intro e; simpa [e] using z.property 0
    have hu (i : Fin 4) : ‖z.val i/z.val 0‖=1 := by
      rw [norm_div,z.property i,z.property 0,div_one]
    have hb := hbound (z.val 1/z.val 0) (z.val 2/z.val 0)
      (z.val 3/z.val 0) (hu 1) (hu 2) (hu 3)
    rw [hz]
    apply ENNReal.ofReal_le_ofReal
    rw [flat_free_eval_torus z.val h₀, norm_mul,norm_pow,z.property 0,one_pow,one_mul,
      norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
    calc
      _ ≤ (flatScaledValue : ℝ)/(1000*21972823) := div_le_div_of_nonneg_right hb (by norm_num)
      _ = _ := by norm_num [flatScaledValue,flatParameter]
  · let z : Torus 4 := ⟨![1,-1,-1,1], fun i => by fin_cases i <;> simp⟩
    have h := le_iSup (fun w : Torus 4 => ENNReal.ofReal ‖MvPolynomial.eval w.val (freeFamily (flatParameter : ℝ))‖) z
    change ENNReal.ofReal ‖MvPolynomial.eval ![1,-1,-1,1] (freeFamily (flatParameter : ℝ))‖ ≤ _ at h
    rw [flat_candidate_eval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num [flatParameter])] at h
    exact h

theorem flat_free_scalar_eq_of_outside
    (hext : ∀ r s t : Fin 4, OutsideWitness (flatRetained r s t) RationalBox.unit
      (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s t))) :
    polydiskNorm (freeFamily (flatParameter : ℝ)) =
      ENNReal.ofReal ((978+(flatParameter : ℝ))/1000) :=
  flat_free_scalar_eq_of_torus_bound (flatPoint_bound_of_outside hext)

theorem flat_free_ratio_of_outside
    (hext : ∀ r s t : Fin 4, OutsideWitness (flatRetained r s t) RationalBox.unit
      (coefficientTable (defect flatIntegerCoefficients flatScaledValue r s t))) :
    ENNReal.ofReal (1241/1000) * polydiskNorm (freeFamily (flatParameter : ℝ)) <
      schurAglerNorm (freeFamily (flatParameter : ℝ)) :=
  flat_free_ratio_of_scalar_bound (flat_free_scalar_eq_of_outside hext).le

end Tridisk.FreeCoordinate
