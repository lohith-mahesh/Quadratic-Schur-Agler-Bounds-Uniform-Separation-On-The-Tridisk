import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Complex.Order

/-! # Finite coordinate forms for grid perturbations -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The sesquilinear form for the (not necessarily invertible) matrix metric. -/
noncomputable def form (G : Matrix ι ι ℂ) (x y : ι → ℂ) : ℂ :=
  star x ⬝ᵥ G *ᵥ y

noncomputable def energy (G : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (form G x x).re

noncomputable def sumNorm (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖

noncomputable def sumNormSq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem sumNorm_nonneg (x : ι → ℂ) : 0 ≤ sumNorm x := by
  unfold sumNorm
  positivity

theorem sumNormSq_nonneg (x : ι → ℂ) : 0 ≤ sumNormSq x := by
  unfold sumNormSq
  positivity

theorem sumNorm_sq_le (x : ι → ℂ) : (sumNorm x)^2 ≤ Fintype.card ι * sumNormSq x := by
  simpa [sumNorm, sumNormSq] using
    (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : ι => 1) (fun i => ‖x i‖))

theorem form_norm_le {G : Matrix ι ι ℂ} (hG : ∀ i j, ‖G i j‖ ≤ 1)
    (x y : ι → ℂ) : ‖form G x y‖ ≤ sumNorm x * sumNorm y := by
  unfold form dotProduct sumNorm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∑ j, G i j * y j‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hG i j) (norm_nonneg (y j))

/-- One perturbing coordinate wrap costs at most \(2w+w^2\) times the
Euclidean size bound of the metric. No positivity is used in the perturbation. -/
theorem energy_wrap_le {G : Matrix ι ι ℂ} (hG : ∀ i j, ‖G i j‖ ≤ 1)
    (w : ℝ) (hw : 0 ≤ w) {x a b : ι → ℂ}
    (ha : sumNorm a ≤ sumNorm x) (hb : sumNorm b ≤ sumNorm x) :
    energy G (a + (w : ℂ) • b) ≤
      energy G a + (2*w+w^2) * (Fintype.card ι : ℝ) * sumNormSq x := by
  have h (u v : ι → ℂ) (hu : sumNorm u ≤ sumNorm x) (hv : sumNorm v ≤ sumNorm x) :
      (form G u v).re ≤ (sumNorm x)^2 :=
    (Complex.re_le_norm _).trans ((form_norm_le hG u v).trans (by
      rw [pow_two]
      exact mul_le_mul hu hv (sumNorm_nonneg v) (sumNorm_nonneg x)))
  have he :
      energy G (a + (w : ℂ) • b) =
        energy G a + w * (form G a b).re + w * (form G b a).re +
          w ^ 2 * (form G b b).re := by
    simp only [energy, form, star_add, star_smul, Complex.star_def,
      Complex.conj_ofReal, mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  calc
    energy G (a + (w : ℂ) • b)
      ≤ energy G a + (2*w+w^2) * (sumNorm x)^2 := by
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_left (h a b ha hb) hw,
          mul_le_mul_of_nonneg_left (h b a hb ha) hw,
          mul_le_mul_of_nonneg_left (h b b hb hb) (sq_nonneg w)]
    _ ≤ energy G a + (2*w+w^2) * (Fintype.card ι : ℝ) * sumNormSq x := by
      rw [mul_assoc]
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left (sumNorm_sq_le x) (by positivity)

end Tridisk.FiniteMoments.Grid
