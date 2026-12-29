import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Two-row polarization for complex bilinear quadratic pairings. The
bilinear identity uses no conjugation; the size identity uses the usual
Hermitian norm. -/

namespace Tridisk

variable {ι : Type*} [Fintype ι]

noncomputable def polarizedColumn (x y : ι → ℂ) : Sum ι ι → ℂ
  | .inl i => (x i + y i) / 2
  | .inr i => Complex.I * ((x i - y i) / 2)

theorem polarizedColumn_bilinear (x y u v : ι → ℂ) :
    (∑ k, polarizedColumn x y k * polarizedColumn u v k) =
      ((∑ i, x i * v i) + (∑ i, y i * u i)) / 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [polarizedColumn]
  have hI := Complex.I_sq
  linear_combination
    ((x i - y i) * (u i - v i) / 4) * hI

theorem polarizedColumn_normSq (x y : ι → ℂ) :
    (∑ k, ‖polarizedColumn x y k‖ ^ 2) =
      ((∑ i, ‖x i‖ ^ 2) + (∑ i, ‖y i‖ ^ 2)) / 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [polarizedColumn, norm_mul, Complex.norm_I, one_mul, Complex.sq_norm,
    Complex.normSq_div, Complex.normSq_ofNat, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem polarizedColumn_subunit (x y : ι → ℂ)
    (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) (hy : ∑ i, ‖y i‖ ^ 2 ≤ 1) :
    ∑ k, ‖polarizedColumn x y k‖ ^ 2 ≤ 1 := by
  rw [polarizedColumn_normSq]
  linarith

end Tridisk
