import Tridisk.FiniteMoments.GridMetric
import Mathlib.Data.Fin.Tuple.Basic

/-! # Realification of the grid Gram program -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- Real block matrix for a complex linear map, using real and imaginary
coordinates in this order. -/
def realify (A : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  fun u v =>
    if u.1 = 0 then
      if v.1 = 0 then (A u.2 v.2).re else -(A u.2 v.2).im
    else
      if v.1 = 0 then (A u.2 v.2).im else (A u.2 v.2).re

def realCoords (x : ι → ℂ) : Fin 2 × ι → ℝ :=
  fun i => if i.1 = 0 then (x i.2).re else (x i.2).im

omit [Fintype ι] in
theorem realCoords_surjective : Function.Surjective (realCoords (ι := ι)) := by
  intro a
  refine ⟨fun i => ⟨a (0,i), a (1,i)⟩, ?_⟩
  funext u
  rcases u with ⟨i,k⟩
  fin_cases i <;> simp [realCoords]

omit [Fintype ι] in
theorem realify_transpose (A : Matrix ι ι ℂ) :
    (realify A)ᵀ = realify Aᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [realify, Complex.star_def]

omit [Fintype ι] in
theorem realify_injective : Function.Injective (realify (ι := ι)) := by
  intro A B h
  apply Matrix.ext
  intro a b
  apply Complex.ext
  · exact congrFun (congrFun h (0,a)) (0,b)
  · exact congrFun (congrFun h (1,a)) (0,b)

theorem realify_mulVec (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    realify A *ᵥ realCoords x = realCoords (A *ᵥ x) := by
  funext u
  rcases u with ⟨i,a⟩
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, realCoords,
      realify, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_eq_add_neg,
      neg_mul, add_comm]

theorem realify_quadratic (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    realCoords x ⬝ᵥ realify A *ᵥ realCoords x = energy A x := by
  rw [realify_mulVec]
  simp [energy, form, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, realCoords,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Finset.sum_add_distrib]

theorem realify_psd_iff (A : Matrix ι ι ℂ) : (realify A).PosSemidef ↔ A.PosSemidef := by
  have hs : (realify A).IsHermitian ↔ A.IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, realify_transpose,
      realify_injective.eq_iff]
  constructor
  · rintro ⟨hh, h⟩
    refine ⟨hs.mp hh, fun x => ?_⟩
    have hra := h (realCoords x)
    rw [star_trivial, realify_quadratic] at hra
    exact Complex.nonneg_iff.mpr ⟨hra, by
      have he : star (form A x x) = form A x x := by
        simp only [form, ← star_dotProduct_star, Matrix.star_mulVec, (hs.mp hh).eq,
          ← Matrix.dotProduct_mulVec, star_star]
      have he' := congrArg Complex.im he
      simp [Complex.star_def] at he'
      change 0 = (form A x x).im
      linarith⟩
  · rintro ⟨hh, h⟩
    refine ⟨hs.mpr hh, fun a => ?_⟩
    obtain ⟨x,rfl⟩ := realCoords_surjective a
    rw [star_trivial, realify_quadratic]
    exact (Complex.nonneg_iff.mp (h x)).1

omit [Fintype ι] in
theorem realify_isRational (A : Matrix ι ι ℂ) (R I : Matrix ι ι ℚ)
    (hR : ∀ i j, (A i j).re = R i j) (hI : ∀ i j, (A i j).im = I i j) :
    ∃ B : Matrix (Fin 2 × ι) (Fin 2 × ι) ℚ, ∀ u v, realify A u v = B u v := by
  refine ⟨fun u v =>
    if u.1 = 0 then if v.1 = 0 then R u.2 v.2 else -I u.2 v.2
    else if v.1 = 0 then I u.2 v.2 else R u.2 v.2, ?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [realify, hR, hI]

end Tridisk.FiniteMoments.Grid
