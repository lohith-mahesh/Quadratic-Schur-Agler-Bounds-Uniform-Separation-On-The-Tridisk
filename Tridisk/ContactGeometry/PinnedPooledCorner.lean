import Tridisk.ContactGeometry.LocalSpectralJointBounds
import Tridisk.ContactGeometry.LocalPooledLinear
import Tridisk.FiniteMoments.PinnedMonomialOrbits
import Tridisk.Homogeneous.EquilateralPolynomial

/-! Exact jointly aggregated moment bounds at the pinned level-two corner. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset Tridisk.FiniteMoments
open scoped InnerProductSpace

private theorem re_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
  have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x y)
  simpa only [Complex.star_def, Complex.conj_re] using h.symm

private theorem pooled_equilateral_corner_formula {G : Gram 3 2} (hG : IsPinnedGram G)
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

/-- The jointly pooled complex and real moment bounds for the level-two
pinned corner near a norming equilateral functional. -/
theorem pinned_equilateral_pooled_corner {G : Gram 3 2} (hG : IsPinnedGram G)
    (y : GramHilbert hG.posSemidef) (hy : ‖y‖ = 1) :
    let F := fun p => ⟪y,pinnedMomentVector hG p⟫_ℂ
    let d := 3*(alpha+1)-(F equilateralPolynomial).re
    let e := fun i j => F (X i*X j) - (if i=j then (1:ℂ) else -1/2)
    0 ≤ d ∧
    Real.sqrt (∑ i, ‖F (X i)‖^2) ≤ 19*Real.sqrt d ∧
    Real.sqrt (∑ i, ‖e i i‖^2) ≤ 3*Real.sqrt d ∧
    Real.sqrt (‖e 0 1‖^2+‖e 0 2‖^2+‖e 1 2‖^2) ≤ (711/100)*Real.sqrt d ∧
    (∀ i, (e i i).re ≤ 0) ∧ (∑ i,-(e i i).re) ≤ 5*d ∧
    |(e 0 1).re+(e 0 2).re+(e 1 2).re| ≤ 6*d := by
  let F := fun p => ⟪y,pinnedMomentVector hG p⟫_ℂ
  let d := 3*(alpha+1)-(F equilateralPolynomial).re
  let e := fun i j => F (X i*X j) - (if i=j then (1:ℂ) else -1/2)
  let A := fun i : Fin 3 => pinnedExtendedShift hG 1 (by decide) i
  let x := pinnedUnit hG
  let U := fun i : Fin 3 => A i x
  let V := fun i : Fin 3 => (ContinuousLinearMap.adjoint (A i)) y
  let Δ := 6-(∑ i, ‖U i‖^2)-(∑ i, ‖V i‖^2)
  let E := ∑ i, ‖U i-V i‖^2
  let p := ‖∑ i,U i‖
  let q := ‖∑ i,V i‖
  let μ := fun i j => ⟪V i,U j⟫_ℂ
  have hA (i : Fin 3) : ‖A i‖ ≤ 1 := pinnedExtendedShift_norm_le hG (by decide) i
  have hU (i : Fin 3) : ‖U i‖ ≤ 1 := by
    exact ((A i).le_opNorm x).trans (by simpa [x] using hA i)
  have hV (i : Fin 3) : ‖V i‖ ≤ 1 := by
    simpa [V, hy] using ((ContinuousLinearMap.adjoint (A i)).le_opNorm y).trans
      (by simpa [hy] using hA i)
  have hm : 7/4 ≤ alpha+1 := by linarith only [alpha_bounds.1]
  have hm' : 8/15 ≤ 2*(alpha+1)-3 := by
    have hh : (18/5 : ℝ) ≤ Real.sqrt 13 := (sq_le_sq₀ (by norm_num) (by positivity)).1
      (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]; norm_num)
    dsimp [alpha]
    linarith only [hh]
  have hm₃ : alpha+1 ≤ 3 := by linarith only [alpha_bounds.2]
  have hS := spectral_deficit_pooled U V hm hm' hm₃ hU hV
  dsimp only at hS
  rw [← pooled_equilateral_corner_formula hG y] at hS
  obtain ⟨hd,hbudget,hlin,hrow,hreal,hreal'⟩ := hS
  have hμ (i j : Fin 3) : F (X i*X j) = μ i j := by
    simp only [F,pinnedMomentVector_pair]
    change ⟪y,A i (U j)⟫_ℂ = _
    rw [← (A i).adjoint_inner_left]
  have hsym (i j : Fin 3) : μ i j = μ j i := by rw [← hμ,← hμ,mul_comm]
  have hL : Real.sqrt (∑ i, ‖F (X i)‖^2) ≤ 19*Real.sqrt d := by
    have hh := pooled_corner_linear A hA x y (pinnedUnit_norm hG) hy
      (pinnedExtendedShift_commutes_on_unit hG)
    dsimp only at hh
    have hf (i : Fin 3) : ‖F (X i)‖ = ‖⟪U i,y⟫_ℂ‖ := by
      simp only [F,pinnedMomentVector_linear]
      change ‖⟪y,U i⟫_ℂ‖ = _
      rw [← inner_conj_symm (𝕜 := ℂ) y (U i),Complex.norm_conj]
    simpa only [hf] using hh.trans hlin
  have hsD (i : Fin 3) : ‖e i i‖ ≤ ‖A i (U i)-y‖ := by
    have hyself : ⟪y,y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
    have ht := norm_inner_le_norm y (A i (U i)-y) (𝕜 := ℂ)
    rw [inner_sub_right,hyself,hy,one_mul] at ht
    simp only [e,if_pos rfl,F,pinnedMomentVector_pair]
    exact ht
  have hD : Real.sqrt (∑ i, ‖e i i‖^2) ≤ 3*Real.sqrt d := by
    have hh := pooled_corner_diagonal_error A hA x y (pinnedUnit_norm hG) hy
    refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hsD i))) ?_
    exact hh.trans hbudget
  have hOff : Real.sqrt (‖e 0 1‖^2+‖e 0 2‖^2+‖e 1 2‖^2) ≤ (711/100)*Real.sqrt d := by
    have he (i j : Fin 3) (hij : i ≠ j) : e i j = μ i j+1/2 := by
      simp only [e,hμ,if_neg hij,neg_div,sub_neg_eq_add]
    have hf (i : Fin 3) : e i i = μ i i-1 := by simp only [e,hμ,if_pos rfl,if_true]
    have hh := pooled_corner_off_diagonal U V hU hV hsym
    simp only [he 0 1 (by decide),he 0 2 (by decide),he 1 2 (by decide)]
    change Real.sqrt (‖μ 0 1+1/2‖^2+‖μ 0 2+1/2‖^2+‖μ 1 2+1/2‖^2) ≤
      Real.sqrt 3*min p q+Real.sqrt (∑ i, ‖μ i i-1‖^2) at hh
    simp_rw [← hf] at hh
    change Real.sqrt 3*min p q ≤ (411/100)*Real.sqrt d at hrow
    linarith only [hh,hrow,hD]
  have hDre (i : Fin 3) : (e i i).re ≤ 0 := by
    have h := (Complex.re_le_norm (μ i i)).trans ((norm_inner_le_norm (V i) (U i)
      (𝕜 := ℂ)).trans (mul_le_one₀ (hV i) (norm_nonneg _) (hU i)))
    simpa only [e,hμ,if_pos rfl,if_true,Complex.sub_re,Complex.one_re,sub_nonpos] using h
  have hDsum : (∑ i,-(e i i).re) = (Δ+E)/2 := by
    have h (i : Fin 3) : ‖U i-V i‖^2 = ‖U i‖^2-2*(μ i i).re+‖V i‖^2 := by
      have hh := norm_sub_sq (𝕜 := ℂ) (U i) (V i)
      change _ = ‖U i‖^2-2*(⟪U i,V i⟫_ℂ).re+‖V i‖^2 at hh
      rwa [re_inner_swap (U i) (V i)] at hh
    simp only [Δ,E,e,hμ,if_pos rfl,if_true,Complex.sub_re,Complex.one_re,h,Fin.sum_univ_three]
    ring
  have hOffsum : 2*((e 0 1).re+(e 0 2).re+(e 1 2).re) =
      (⟪∑ i, V i, ∑ i, U i⟫_ℂ).re+(∑ i,-(e i i).re) := by
    have hμsum : ⟪∑ i,V i, ∑ i,U i⟫_ℂ = ∑ i, ∑ j, μ i j := by
      simp only [μ,inner_sum,sum_inner]
      exact sum_comm
    rw [hμsum]
    simp only [e,hμ,Fin.sum_univ_three,if_pos rfl,if_true,
      if_neg (show (0 : Fin 3) ≠ 1 by decide),if_neg (show (0 : Fin 3) ≠ 2 by decide),
      if_neg (show (1 : Fin 3) ≠ 2 by decide),Complex.sub_re,Complex.one_re,Complex.add_re,
      show ((-1/2 : ℂ)).re = -(1/2 : ℝ) by norm_num]
    rw [hsym 1 0,hsym 2 0,hsym 2 1]
    ring
  have hOffre : |(e 0 1).re+(e 0 2).re+(e 1 2).re| ≤ 6*d := by
    let W := ⟪∑ i,V i, ∑ i,U i⟫_ℂ
    have h := (Complex.abs_re_le_norm W).trans (norm_inner_le_norm _ _ (𝕜 := ℂ))
    have h' := abs_add_le W.re (∑ i,-(e i i).re)
    rw [← hOffsum,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))] at h'
    have h₀ : 0 ≤ ∑ i,-(e i i).re := sum_nonneg fun i _ => neg_nonneg.2 (hDre i)
    rw [abs_of_nonneg h₀,hDsum] at h'
    change |W.re| ≤ q*p at h
    rw [mul_comm q p] at h
    change (p*q+(Δ+E)/2)/2 ≤ 6*d at hreal'
    refine le_trans ?_ hreal'
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    exact (mul_comm _ _).le.trans (h'.trans (add_le_add_right h _))
  exact ⟨hd,hL,hD,hOff,hDre,hDsum ▸ hreal,hOffre⟩

end Tridisk.ContactGeometry
