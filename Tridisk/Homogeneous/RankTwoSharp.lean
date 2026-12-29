import Tridisk.Homogeneous.OptimalTakagi
import Tridisk.Homogeneous.RankTwoUpper

/-! The sharp homogeneous comparison on tridisk coefficient matrices of
rank at most two. This branch does not require interval certificates. -/

namespace Tridisk

open Matrix
open scoped ENNReal Matrix

private theorem rankTwo_scalar_of_normalized (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (hRank : A.rank ≤ 2)
    (hn : schurAglerNorm (quadraticPolynomial A) = 1) :
    ENNReal.ofReal (8/9) ≤ polydiskNorm (quadraticPolynomial A) := by
  by_cases hs : polydiskNorm (quadraticPolynomial A) < 1
  · obtain ⟨W,d,t,r,hW,hd,hD,_,hr,hm,hq,ht⟩ := exists_tridisk_weighted_normalForm A hA hn hs
    have ht' : t = 0 := ht hRank
    exact rankTwo_upper_of_weighted_normalForm _ W (Matrix.mem_unitaryGroup_iff.mp hW)
      (Matrix.mem_unitaryGroup_iff'.mp hW) d r hr.1 hr.2 hd hD hm (fun z => by
        simpa [ht'] using hq z)
  · exact ((ENNReal.ofReal_le_ofReal (by norm_num : (8/9 : ℝ) ≤ 1)).trans_eq
      ENNReal.ofReal_one).trans (le_of_not_gt hs)

private theorem rank_preserved_by_scalar {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (hc : c ≠ 0) : (c • A).rank = A.rank := by
  rw [Matrix.smul_eq_diagonal_mul, Matrix.rank_mul_eq_right_of_isUnit_det]
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ => hc))

theorem rankTwo_scalar_lower (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (hRank : A.rank ≤ 2) :
    ENNReal.ofReal (8/9) * schurAglerNorm (quadraticPolynomial A) ≤
      polydiskNorm (quadraticPolynomial A) := by
  by_cases hp : quadraticPolynomial A = 0
  · have hz : schurAglerNorm (0 : Polynomial 3) = 0 := by
      simpa using schurAglerNorm_const_mul (0 : ℂ) (0 : Polynomial 3)
    rw [hp, hz, mul_zero]
    exact zero_le _
  obtain ⟨c,hc,hcNorm⟩ := exists_normalizing_quadraticScale A hp
  let B : Matrix (Fin 3) (Fin 3) ℂ := (c : ℂ) • A
  have hB : B.IsSymm := by
    change ((c : ℂ) • A)ᵀ = (c : ℂ) • A
    rw [Matrix.transpose_smul, hA]
  have hBnorm : schurAglerNorm (quadraticPolynomial B) = 1 := hcNorm
  have hBrad : B.rank ≤ 2 := by
    change ((c : ℂ) • A).rank ≤ 2
    rw [rank_preserved_by_scalar A _ (Complex.ofReal_ne_zero.mpr hc.ne')]
    exact hRank
  have hb (a : ℂ) : quadraticPolynomial (a • A) = MvPolynomial.C a * quadraticPolynomial A :=
    quadraticPolynomial_scale A a
  have hm := rankTwo_scalar_of_normalized B hB hBrad hBnorm
  dsimp only [B] at hBnorm hm
  rw [hb, schurAglerNorm_const_mul] at hBnorm
  rw [hb, polydiskNorm_const_mul] at hm
  let C := ENNReal.ofReal ‖(c : ℂ)‖
  let K := ENNReal.ofReal (8/9 : ℝ)
  have he : C * (K * schurAglerNorm (quadraticPolynomial A)) = K := by
    calc
      _ = K * (C * schurAglerNorm (quadraticPolynomial A)) := by ac_rfl
      _ = _ := by rw [hBnorm, mul_one]
  have hC : C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hc.ne'))
  apply (ENNReal.mul_le_mul_left hC ENNReal.ofReal_ne_top).mp
  rw [he]
  exact hm

theorem rankTwo_schurAgler_upper (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.IsSymm) (hRank : A.rank ≤ 2) :
    schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal (9/8) * polydiskNorm (quadraticPolynomial A) := by
  have h := mul_le_mul_left' (rankTwo_scalar_lower A hA hRank) (ENNReal.ofReal (9/8 : ℝ))
  have hc : ENNReal.ofReal (9/8 : ℝ) * ENNReal.ofReal (8/9 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9/8)]
    norm_num
  rwa [← mul_assoc, hc, one_mul] at h

/-- The explicit rank-two witness and the universal estimate meet at 9/8. -/
theorem rankTwo_sharp_constant :
    IsLeast {c : ℝ≥0∞ | ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm → A.rank ≤ 2 →
      schurAglerNorm (quadraticPolynomial A) ≤ c * polydiskNorm (quadraticPolynomial A)}
      (ENNReal.ofReal (9/8)) := by
  refine ⟨fun A hA hRank => rankTwo_schurAgler_upper A hA hRank, ?_⟩
  intro c hc
  have hSymm : rankTwoCoefficients.IsSymm := by
    ext i j
    simp [rankTwoCoefficients, symmetricCoefficients, Matrix.transpose_apply, eq_comm]
  have H := hc rankTwoCoefficients hSymm rankTwoCoefficients_rank.le
  change schurAglerNorm rankTwoPolynomial ≤ c * polydiskNorm rankTwoPolynomial at H
  rw [rankTwoPolynomial_schurAglerNorm, rankTwoPolynomial_polydiskNorm] at H
  apply (ENNReal.mul_le_mul_right (by norm_num : (8 : ℝ≥0∞) ≠ 0) (by simp)).mp
  have he : ENNReal.ofReal (9/8 : ℝ) * 8 = 9 := by
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9/8)]
    norm_num
  rw [he]
  exact H

end Tridisk
