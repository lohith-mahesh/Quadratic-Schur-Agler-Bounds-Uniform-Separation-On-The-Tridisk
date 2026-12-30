import Tridisk.FreeCoordinate.PeakAngularMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Independence of the lifts of the four orbit points in the retained
rectangle, using two scalar imaginary-part enclosures. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates
open scoped ComplexConjugate Matrix

def orbitLift (x y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,x,y,z; 1,y,x,-z; 1,conj x,conj y,conj z; 1,conj y,conj x,-conj z]

theorem orbitLift_det (x y z : ℂ) :
    (orbitLift x y z).det = -2 * ((x+y)-conj (x+y)) *
      ((x-y)*conj z - conj ((x-y)*conj z)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, orbitLift, Matrix.submatrix_apply,
    Fin.succ_succAbove_zero, Fin.succ_succAbove_one,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 by decide]
  ring

def orbitLiftFirstInterval (a : Fin 3 → ComplexInterval) : Interval :=
  ((a 0).add (a 1)).im

def orbitLiftSecondInterval (a : Fin 3 → ComplexInterval) : Interval :=
  (ComplexInterval.mul peakScale ((a 0).add (a 1).neg) ⟨(a 2).re, (a 2).im.neg⟩).im

theorem orbitLift_checked :
    (orbitLiftFirstInterval (peakChart 2)).upper < 0 ∧
      (orbitLiftSecondInterval (peakChart 2)).upper < 0 := by decide +kernel

private theorem sub_conj_ne_zero {v : ℂ} (h : v.im ≠ 0) : v - conj v ≠ 0 := by
  intro hz
  have hh := congrArg Complex.im hz
  simp at hh
  exact h (by linarith only [hh])

theorem orbitLift_independent_in_rectangle (u : Fin 3 → ℝ)
    (hu : ∀ i, (peakEndpoints 2 i).Encloses peakScale (u i)) :
    LinearIndependent ℂ ((orbitLift (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2))) : Fin 4 → Fin 4 → ℂ) := by
  have h (i : Fin 3) := chartInterval_sound (peakRotation 2 i) (hu i)
  have h₀ : (peakChart 2 0).Encloses peakScale (chart 2 (u 0)) := h 0
  have h₁ : (peakChart 2 1).Encloses peakScale (chart 2 (u 1)) := h 1
  have h₂ : (peakChart 2 2).Encloses peakScale (chart 0 (u 2)) := h 2
  have h₃ : (orbitLiftFirstInterval (peakChart 2)).Encloses peakScale
      (chart 2 (u 0) + chart 2 (u 1)).im :=
    (ComplexInterval.encloses_add h₀ h₁).2
  have hconj : (⟨(peakChart 2 2).re, (peakChart 2 2).im.neg⟩ : ComplexInterval).Encloses
      peakScale (conj (chart 0 (u 2))) := ⟨h₂.1, Interval.encloses_neg h₂.2⟩
  have h₄ : (orbitLiftSecondInterval (peakChart 2)).Encloses peakScale
      ((chart 2 (u 0) - chart 2 (u 1)) * conj (chart 0 (u 2))).im := by
    simpa only [sub_eq_add_neg] using (ComplexInterval.encloses_mul peakScale_pos
      (ComplexInterval.encloses_add h₀ (ComplexInterval.encloses_neg h₁)) hconj).2
  have hnonzero {a : Interval} {v : ℝ} (hav : a.Encloses peakScale v) (ha : a.upper < 0) : v ≠ 0 := by
    intro he
    have h := hav.2
    rw [he, mul_zero] at h
    exact (not_le_of_gt ha) (by exact_mod_cast h)
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  change (orbitLift (chart 2 (u 0)) (chart 2 (u 1)) (chart 0 (u 2))).det ≠ 0
  rw [orbitLift_det]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_conj_ne_zero (hnonzero h₃ orbitLift_checked.1)))
    (sub_conj_ne_zero (hnonzero h₄ orbitLift_checked.2))

end Tridisk.FreeCoordinate

