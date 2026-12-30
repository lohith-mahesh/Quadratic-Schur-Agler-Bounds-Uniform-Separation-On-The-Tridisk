import Tridisk.ContactGeometry.LocalSpectralGap
import Tridisk.ContactGeometry.CornerMomentStability
import Tridisk.FiniteMoments.PinnedMonomialOrbits
import Tridisk.Homogeneous.EquilateralPolynomial

/-! Extract the moment constraints at a nearly norming equilateral pinned
corner. The extended operators are used only through their two-step
orbits from the constant vector. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset
open Tridisk.FiniteMoments
open scoped InnerProductSpace

private theorem re_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
  have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x y)
  simpa only [Complex.star_def, Complex.conj_re] using h.symm

private theorem equilateral_corner_formula {G : Gram 3 2} (hG : IsPinnedGram G)
    (y : GramHilbert hG.posSemidef) :
    let A := fun i : Fin 3 => pinnedExtendedShift hG 1 (by decide) i
    let x := pinnedUnit hG
    let X := fun i => A i x
    let Y := fun i => (ContinuousLinearMap.adjoint (A i)) y
    (⟪y, pinnedMomentVector hG equilateralPolynomial⟫_ℂ).re =
      (alpha+1)*(∑ i, (⟪X i,Y i⟫_ℂ).re) - (⟪∑ i, X i, ∑ i, Y i⟫_ℂ).re := by
  dsimp only
  let A := fun i : Fin 3 => pinnedExtendedShift hG 1 (by decide) i
  let x := pinnedUnit hG
  let X' := fun i : Fin 3 => A i x
  let Y := fun i : Fin 3 => (ContinuousLinearMap.adjoint (A i)) y
  change _ = (alpha+1)*(∑ i, (⟪X' i,Y i⟫_ℂ).re) - (⟪∑ i, X' i, ∑ i, Y i⟫_ℂ).re
  have he : equilateralPolynomial =
      ∑ i : Fin 3, ∑ j : Fin 3, symmetricCoefficients (alpha : ℂ) (-1) i j • (X i*X j) := by
    simp [equilateralPolynomial, quadraticPolynomial, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hpair (i j : Fin 3) :
      polynomialMomentLinear hG.posSemidef (X i*X j) = A i (X' j) :=
    pinnedMomentVector_pair hG i j
  have hcoeff (i j : Fin 3) :
      symmetricCoefficients (alpha : ℂ) (-1) i j =
        (if i = j then ((alpha+1 : ℝ) : ℂ) else 0)-1 := by
    by_cases h : i = j <;> simp [symmetricCoefficients, h]
  have hs : (∑ i : Fin 3, ∑ j : Fin 3,
      symmetricCoefficients (alpha : ℂ) (-1) i j * ⟪Y i, X' j⟫_ℂ) =
      ((alpha+1 : ℝ) : ℂ)*(∑ i, ⟪Y i,X' i⟫_ℂ) - ⟪∑ i, Y i, ∑ i, X' i⟫_ℂ := by
    simp only [hcoeff, sub_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
      ite_mul, zero_mul, one_mul, ← mul_sum, inner_sum, sum_inner]
    rw [show (∑ i : Fin 3, ∑ j : Fin 3, ⟪Y i, X' j⟫_ℂ) =
      ∑ j : Fin 3, ∑ i : Fin 3, ⟪Y i, X' j⟫_ℂ from sum_comm]
  change (⟪y, polynomialMomentLinear hG.posSemidef equilateralPolynomial⟫_ℂ).re = _
  rw [he]
  simp only [map_sum, map_smul, hpair, inner_sum, inner_smul_right]
  simp_rw [← ContinuousLinearMap.adjoint_inner_left]
  change (∑ i, ∑ j, symmetricCoefficients (alpha : ℂ) (-1) i j * ⟪Y i, X' j⟫_ℂ).re = _
  rw [hs]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum]
  have hd : (∑ i, (⟪Y i, X' i⟫_ℂ).re) = ∑ i, (⟪X' i, Y i⟫_ℂ).re :=
    sum_congr rfl fun i _ => re_inner_swap (Y i) (X' i)
  rw [hd, re_inner_swap (∑ i, Y i) (∑ i, X' i)]
  simp only [inner_sum, Complex.re_sum]

theorem pinned_equilateral_corner_stability {G : Gram 3 2} (hG : IsPinnedGram G)
    (y : GramHilbert hG.posSemidef) (hy : ‖y‖ = 1) :
    let δ := 3*(alpha+1) - (⟪y, pinnedMomentVector hG equilateralPolynomial⟫_ℂ).re
    0 ≤ δ ∧
      (∀ i : Fin 3, ‖⟪y, pinnedMomentVector hG (X i)⟫_ℂ‖ ≤ 46*Real.sqrt δ) ∧
      (∀ i j : Fin 3, ‖⟪y, pinnedMomentVector hG (X i*X j)⟫_ℂ -
        (if i = j then (1 : ℂ) else -1/2)‖ ≤ 14*Real.sqrt δ) := by
  let A := fun i : Fin 3 => pinnedExtendedShift hG 1 (by decide) i
  let x := pinnedUnit hG
  let U := fun i : Fin 3 => A i x
  let V := fun i : Fin 3 => (ContinuousLinearMap.adjoint (A i)) y
  let δ := 3*(alpha+1) - (⟪y, pinnedMomentVector hG equilateralPolynomial⟫_ℂ).re
  have hA (i : Fin 3) : ‖A i‖ ≤ 1 := pinnedExtendedShift_norm_le hG (by decide) i
  have hU (i : Fin 3) : ‖U i‖ ≤ 1 := by
    exact ((A i).le_opNorm x).trans (by simpa [x] using hA i)
  have hV (i : Fin 3) : ‖V i‖ ≤ 1 := by
    simpa [V, hy] using ((ContinuousLinearMap.adjoint (A i)).le_opNorm y).trans
      (by simpa [hy] using hA i)
  have hC := spectral_deficit_controls U V hU hV
    (by linarith [alpha_bounds.1] : (7/4 : ℝ) ≤ alpha+1)
    (by linarith [alpha_bounds.2] : alpha+1 ≤ 3)
  have he : (⟪y, pinnedMomentVector hG equilateralPolynomial⟫_ℂ).re =
      (alpha+1)*(∑ i, (⟪U i,V i⟫_ℂ).re) - (⟪∑ i, U i, ∑ i, V i⟫_ℂ).re :=
    equilateral_corner_formula hG y
  dsimp only at hC
  rw [← he] at hC
  obtain ⟨hδ,hUd,hVd,hUsum,_,hD⟩ := hC
  have hs := Real.sq_sqrt hδ
  have hn := Real.sqrt_nonneg δ
  have hSum : ‖∑ i, U i‖ ≤ 4*Real.sqrt δ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    nlinarith only [hUsum, hs]
  have hh (i : Fin 3) : ‖U i-V i‖ ≤ 3*Real.sqrt δ := by
    have h := (single_le_sum (s := univ) (f := fun k => ‖U k-V k‖^2)
      (fun k _ => sq_nonneg _) (mem_univ i)).trans hD
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    nlinarith only [h, hs]
  have hSt := stable_corner_moments A hA (pinnedUnit_norm hG) hy
    (pinnedExtendedShift_commutes_on_unit hG) hn hSum hh
    (fun i => by rw [hs]; exact hUd i) (fun i => by rw [hs]; exact hVd i)
  obtain ⟨hlin, hdiag, hoff⟩ := hSt
  refine ⟨hδ, ?_, ?_⟩
  · intro i
    rw [pinnedMomentVector_linear hG i]
    change ‖⟪y,U i⟫_ℂ‖ ≤ _
    rw [← inner_conj_symm (𝕜 := ℂ) y (U i)]
    exact (Complex.norm_conj _).trans_le (hlin i)
  · intro i j
    rw [pinnedMomentVector_pair hG i j]
    have hyself : ⟪y,y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
    change ‖⟪y,A i (U j)⟫_ℂ-(if i = j then (1 : ℂ) else -1/2)‖ ≤ _
    by_cases hh' : i = j
    · subst j
      rw [if_pos rfl, ← hyself, ← inner_sub_right]
      have h := norm_inner_le_norm y (A i (U i)-y) (𝕜 := ℂ)
      rw [hy, one_mul] at h
      exact h.trans ((hdiag i).trans (by linarith))
    · rw [if_neg hh', neg_div, sub_neg_eq_add]
      have h := norm_inner_le_norm y (A i (U j)+((1/2 : ℝ) : ℂ) • y) (𝕜 := ℂ)
      rw [hy, one_mul, inner_add_right, inner_smul_right, hyself, mul_one] at h
      exact (by simpa using h.trans (hoff i j hh'))

end Tridisk.ContactGeometry
