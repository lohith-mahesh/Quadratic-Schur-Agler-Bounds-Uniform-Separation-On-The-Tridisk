import Tridisk.FiniteMoments.GridSamplingLaurent

/-! # Bounded integer frequency sums have polynomial numerators -/

namespace Tridisk.FiniteMoments.Grid

open Polynomial
open scoped BigOperators ComplexConjugate

private theorem angleExp_conj (t : ℝ) : conj (angleExp t) = (angleExp t)⁻¹ := by
  apply (mul_right_cancel₀ (angleExp_ne_zero t))
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, angleExp_norm,
    one_pow, Complex.ofReal_one, inv_mul_cancel₀ (angleExp_ne_zero t)]

private theorem numerator_summand (n : ℕ) (k : ℤ) (c : ℂ)
    (hk : |k| ≤ n) (t : ℝ) :
    ((C (c/2) * X^((n:ℤ)+k).toNat + C ((conj c)/2) * X^((n:ℤ)-k).toNat) : Polynomial ℂ).eval
      (angleExp t) = (angleExp t)^n * ((c * (angleExp t)^k).re : ℂ) := by
  have hl := (abs_le.mp hk).1
  have hh := (abs_le.mp hk).2
  have key (k : ℤ) (h : 0 ≤ (n:ℤ)+k) :
      angleExp t ^ ((n:ℤ)+k).toNat = angleExp t ^ n * angleExp t ^ k := by
    conv_lhs => rw [← zpow_natCast, Int.toNat_of_nonneg h]
    rw [zpow_add₀ (angleExp_ne_zero t), zpow_natCast]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [key k (by omega), sub_eq_add_neg, key (-k) (by omega)]
  have hc : conj (c * (angleExp t)^k) = conj c * (angleExp t)^(-k) := by
    rw [map_mul, map_zpow₀, angleExp_conj, inv_zpow, zpow_neg]
  have he (z : ℂ) : (z.re : ℂ) = (z + conj z)/2 := by
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring
  rw [he, hc]
  ring

theorem frequencySum_hasLaurentNumerator {ι : Type*} [Fintype ι] (n : ℕ)
    (k : ι → ℤ) (c : ι → ℂ) (hk : ∀ i, |k i| ≤ n) :
    HasLaurentNumerator n (fun t => (∑ i, c i * angleExp t ^ k i).re) := by
  classical
  let P (i : ι) : Polynomial ℂ :=
    C (c i/2) * X^((n:ℤ)+k i).toNat + C ((conj (c i))/2) * X^((n:ℤ)-k i).toNat
  refine ⟨∑ i, P i, natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_), ?_⟩
  · unfold P
    have hh := abs_le.mp (hk i)
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le ..).trans
      simp only [natDegree_C, natDegree_X_pow, zero_add]
      omega
    · apply (natDegree_mul_le ..).trans
      simp only [natDegree_C, natDegree_X_pow, zero_add]
      omega
  · intro t
    simp only [eval_finset_sum, Complex.re_sum, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact numerator_summand n (k i) (c i) (hk i) t

end Tridisk.FiniteMoments.Grid
