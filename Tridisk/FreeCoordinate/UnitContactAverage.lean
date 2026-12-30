import Tridisk.FreeCoordinate.ContactDecomposition

/-! Contact values of a norm-one average are shared by all positive-weight
constituents. Together with the variance identity this supplies the analytic
part of the flat-contact extremal decomposition. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

theorem weighted_mul_re (μ : ι → ℝ) (c : ℂ) (x : ι → ℂ) :
    (c * weighted μ x).re = ∑ i, μ i * (c * x i).re := by
  have he : c * weighted μ x = weighted μ (fun i => c * x i) := by
    simp only [weighted, Finset.mul_sum]
    congr 1
    ext i
    ring
  rw [he, weighted_re]

theorem unit_contact_of_weighted (μ : ι → ℝ) (x : ι → ℂ) (hμ : ∑ i, μ i = 1)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hx : ∀ i, ‖x i‖ ≤ 1) (hw : ‖weighted μ x‖ = 1) :
    ∀ i, 0 < μ i → x i = weighted μ x := by
  let w := weighted μ x
  have hw' : ‖w‖ = 1 := hw
  have hreal (i) : (conj w * x i).re ≤ 1 := by
    calc
      _ ≤ ‖conj w * x i‖ := Complex.re_le_norm _
      _ = ‖x i‖ := by rw [Complex.norm_mul, Complex.norm_conj, hw', one_mul]
      _ ≤ 1 := hx i
  have hsq : Complex.normSq w = 1 := by rw [← Complex.norm_mul_self_eq_normSq, hw', one_mul]
  have hav : ∑ i, μ i * (conj w * x i).re = 1 := by
    rw [← weighted_mul_re, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, hsq]
  have hsum : ∑ i, μ i * (1 - (conj w * x i).re) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hav, hμ, sub_self]
  intro i hi
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hμ₀ j) (sub_nonneg.mpr (hreal j)))).mp hsum i (Finset.mem_univ i)
  have he : (conj w * x i).re = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hi.ne')).symm
  have hxi : Complex.normSq (x i) ≤ 1 := by
    rw [← Complex.norm_mul_self_eq_normSq]
    exact mul_le_one₀ (hx i) (norm_nonneg _) (hx i)
  have hdist : Complex.normSq (x i - w) = 0 := by
    apply le_antisymm _ (Complex.normSq_nonneg _)
    rw [Complex.normSq_sub, mul_comm (x i) (conj w), he, hsq]
    linarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hdist)

end Tridisk.FreeCoordinate
