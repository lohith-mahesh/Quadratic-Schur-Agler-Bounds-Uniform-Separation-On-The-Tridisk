import Tridisk.Certificates.PinnedLevelFourProblem
import Tridisk.Certificates.PinnedDualTrace
import Tridisk.FiniteMoments.PinnedRestriction
import Tridisk.Foundations.ScalarTests

/-! The polynomial whose first exact pinned coefficient test occurs at
degree four. The real dual weights are applied to the real part of a
complex Hilbert-space Gram. -/

namespace Tridisk.FiniteMoments

open Matrix
open Tridisk.Certificates.PinnedLevelFour hiding shift

open scoped Matrix InnerProductSpace ENNReal ComplexOrder

private abbrev tableShift := Tridisk.Certificates.PinnedLevelFour.shift

noncomputable section
local instance : DecidableEq (DegreeBall 3 4) := Classical.decEq _

theorem pinnedLevelFourExponent_degree : ∀ i : Fin 35, degree (exponent i) ≤ 4 := by
  decide +kernel

private theorem initial_degree :
    ∀ i : Fin 20, degree (exponent (initialIndex i)) ≤ 3 := by
  decide +kernel

private theorem exponent_shift :
    ∀ k i, exponent (tableShift k i) = exponent (initialIndex i) + coordinate k := by
  decide +kernel

/-- The zero-based graded lexicographic position of a triple. -/
private def exponentCode (a : Exponent 3) : ℕ :=
  let t := a 1 + a 2
  let d := a 0 + t
  d * (d + 1) * (d + 2) / 6 + t * (t + 1) / 2 + a 2

private theorem exponentCode_match : ∀ i : Fin 35, exponentCode (exponent i) = i.val := by
  decide +kernel

private theorem exponent_distinct (i j : Fin 35) (h : exponent i = exponent j) : i = j := by
  apply Fin.ext
  simpa only [exponentCode_match] using congrArg exponentCode h

def levelFourIndex (i : Fin 35) : DegreeBall 3 4 :=
  ⟨exponent i, pinnedLevelFourExponent_degree i⟩

private theorem levelFourIndex_zero : levelFourIndex 0 = constantIndex 3 4 := by
  apply Subtype.ext
  change exponent 0 = 0
  decide +kernel

/-- The degree-two polynomial used to separate the third and fourth pinned tests. -/
def firstExactPinnedPolynomial : Polynomial 3 :=
  ∑ i : Fin 35, MvPolynomial.monomial (asFinsupp (exponent i)) (coefficient i : ℂ)

private def degreeTwoIndex (i : Fin 10) : Fin 35 := ⟨i.val, by omega⟩

private theorem coefficient_small_degree :
    ∀ i : Fin 10, degree (exponent (degreeTwoIndex i)) ≤ 2 := by
  decide +kernel

private theorem coefficient_degree (i : Fin 35) (h : coefficient i ≠ 0) :
    degree (exponent i) ≤ 2 := by
  have hi : i.val < 10 := by
    by_contra! hnot
    exact h (dif_neg (not_lt.mpr hnot))
  exact coefficient_small_degree ⟨i.val, hi⟩

theorem firstExactPinnedPolynomial_degree : firstExactPinnedPolynomial.totalDegree ≤ 2 := by
  classical
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  by_cases hz : coefficient i = 0
  · simp [hz]
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change (asFinsupp (exponent i)).sum (fun _ n => n) ≤ 2
    rw [← degree_asFinsupp]
    exact coefficient_degree i hz

private theorem polynomial_vector :
    polynomialVector 4 firstExactPinnedPolynomial =
      ∑ i : Fin 35, Pi.single (levelFourIndex i) (coefficient i : ℂ) := by
  classical
  funext a
  simp only [polynomialVector_apply, firstExactPinnedPolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_apply, Pi.single_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hi : asFinsupp (exponent i) = Finsupp.equivFunOnFinite.symm a.val ↔
      a = levelFourIndex i := by
    constructor
    · intro h
      exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h).symm
    · rintro rfl
      rfl
  by_cases ha : a = levelFourIndex i
  · rw [if_pos (hi.mpr ha), if_pos ha]
  · rw [if_neg (fun h => ha (hi.mp h)), if_neg ha]

private theorem polynomial_moment {G : Gram 3 4} (hG : IsPinnedGram G) :
    pinnedMomentVector hG firstExactPinnedPolynomial =
      ∑ i : Fin 35, (coefficient i : ℂ) • pinnedBasis hG (levelFourIndex i) := by
  classical
  unfold pinnedMomentVector
  rw [polynomial_vector, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsingle :
      (Pi.single (levelFourIndex i) (coefficient i : ℂ) : Vectors 3 4) =
        (coefficient i : ℂ) • (Pi.single (levelFourIndex i) (1 : ℂ) : Vectors 3 4) := by
    ext j
    by_cases hj : j = levelFourIndex i <;> simp [Pi.single_apply, hj, Pi.smul_apply, smul_eq_mul]
  rw [pinnedBasis, hsingle, map_smul]

private def realFamilyGram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) : Matrix ι ι ℝ := fun i j => (⟪v i, v j⟫_ℂ).re

private theorem realFamilyGram_form {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E) (x : ι → ℝ) :
    star x ⬝ᵥ (realFamilyGram v *ᵥ x) = ‖∑ i, (x i : ℂ) • v i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change _ = (⟪∑ i, (x i : ℂ) • v i, ∑ i, (x i : ℂ) • v i⟫_ℂ).re
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, realFamilyGram,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (⟪v j, v i⟫_ℂ).re = (⟪v i, v j⟫_ℂ).re from
    inner_re_symm (𝕜 := ℂ) (v j) (v i)]
  ring

private theorem realFamilyGram_psd {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E) : (realFamilyGram v).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    change (⟪v j, v i⟫_ℂ).re = (⟪v i, v j⟫_ℂ).re
    exact inner_re_symm (𝕜 := ℂ) (v j) (v i)
  · rw [realFamilyGram_form]
    exact sq_nonneg _

private def realUpperGram {G : Gram 3 4} (hG : IsPinnedGram G) : Matrix (Fin 35) (Fin 35) ℝ :=
  realFamilyGram fun i => pinnedBasis hG (levelFourIndex i)

private theorem placement_pullback (f : Fin 20 → Fin 35) (G : Matrix (Fin 35) (Fin 35) ℝ) :
    (placement ℝ f)ᵀ * G * placement ℝ f = G.submatrix f f := by
  classical
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, placement, ite_mul, mul_ite, Matrix.submatrix_apply]

private def initialBasis {G : Gram 3 4} (hG : IsPinnedGram G) (i : Fin 20) : pinnedGrade hG 3 :=
  ⟨pinnedBasis hG (levelFourIndex (initialIndex i)),
    pinnedBasis_mem_grade hG _ (initial_degree i)⟩

private theorem shift_initialBasis {G : Gram 3 4} (hG : IsPinnedGram G) (k : Fin 3) (i : Fin 20) :
    (pinnedShift hG 3 (by decide) k (initialBasis hG i)).val =
      pinnedBasis hG (levelFourIndex (tableShift k i)) := by
  rw [initialBasis, pinnedShift_basis hG (show 3 < 4 by decide) k _ (initial_degree i)]
  congr 1
  exact Subtype.ext (exponent_shift k i).symm

private theorem realUpperGram_defect {G : Gram 3 4} (hG : IsPinnedGram G) (k : Fin 3) :
    ((placement ℝ initialIndex)ᵀ * realUpperGram hG * placement ℝ initialIndex -
      (placement ℝ (tableShift k))ᵀ * realUpperGram hG * placement ℝ (tableShift k)).PosSemidef := by
  rw [placement_pullback, placement_pullback]
  change (realFamilyGram (fun i => pinnedBasis hG (levelFourIndex (initialIndex i))) -
    realFamilyGram (fun i => pinnedBasis hG (levelFourIndex (tableShift k i)))).PosSemidef
  refine ⟨(realFamilyGram_psd _).1.sub (realFamilyGram_psd _).1, fun x => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, realFamilyGram_form, realFamilyGram_form]
  let v : pinnedGrade hG 3 := ∑ i : Fin 20, (x i : ℂ) • initialBasis hG i
  have hv : v.val = ∑ i : Fin 20, (x i : ℂ) • pinnedBasis hG (levelFourIndex (initialIndex i)) := by
    simp [v, initialBasis]
  have hs : (pinnedShift hG 3 (by decide) k v).val =
      ∑ i : Fin 20, (x i : ℂ) • pinnedBasis hG (levelFourIndex (tableShift k i)) := by
    change (pinnedGrade hG 4).subtype ((pinnedShift hG 3 (by decide) k) v) = _
    simp only [v, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change (x i : ℂ) • (pinnedShift hG 3 (by decide) k (initialBasis hG i)).val = _
    rw [shift_initialBasis]
  rw [← hv, ← hs]
  change 0 ≤ ‖v‖ ^ 2 - ‖pinnedShift hG 3 (by decide) k v‖ ^ 2
  have hb := (pinnedShift hG 3 (by decide) k).le_opNorm v
  have hc := pinnedShift_norm_le hG (show 3 < 4 by decide) k
  have he : ‖pinnedShift hG 3 (by decide) k v‖ ≤ ‖v‖ :=
    hb.trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) he _)

private theorem moment_square_le (cert : ValidCertificate) {G : Gram 3 4} (hG : IsPinnedGram G) :
    ‖pinnedMomentVector hG firstExactPinnedPolynomial‖ ^ 2 ≤ 448 / 3 := by
  classical
  have ho : realUpperGram hG 0 0 = 1 := by
    simp [realUpperGram, realFamilyGram, levelFourIndex_zero, hG.unitConstant]
  have hpos : (realUpperGram hG).PosSemidef := realFamilyGram_psd _
  have h :=
    Tridisk.Certificates.PinnedDual.certificate_upper hpos
      ho (fun i => (coefficient i : ℝ)) (448 / 3) (placement ℝ initialIndex)
      (fun k => placement ℝ (tableShift k)) upperDual cert.upperDual_psd (realUpperGram_defect hG)
      cert.dual_residual_psd
  rw [polynomial_moment hG]
  have hf :
      (fun i => (coefficient i : ℝ)) ⬝ᵥ (realUpperGram hG *ᵥ (fun i => (coefficient i : ℝ))) =
        ‖∑ i : Fin 35, (coefficient i : ℂ) • pinnedBasis hG (levelFourIndex i)‖ ^ 2 := by
    simpa only [realUpperGram, star_trivial, Complex.ofReal_intCast] using
      realFamilyGram_form (fun i => pinnedBasis hG (levelFourIndex i))
        (fun i => (coefficient i : ℝ))
  exact hf ▸ h

theorem firstExactPinnedPolynomial_level_four_le_of_certificate (cert : ValidCertificate) :
    pinnedNorm 4 firstExactPinnedPolynomial ≤ ENNReal.ofReal (Real.sqrt (448 / 3)) := by
  obtain ⟨G, hG, hEq⟩ := pinnedNorm_attains 4 firstExactPinnedPolynomial
  rw [hEq]
  apply ENNReal.ofReal_le_ofReal
  exact Real.le_sqrt_of_sq_le (moment_square_le cert hG)

private noncomputable def w : ℂ := ⟨2 / 3, Real.sqrt 5 / 3⟩

private theorem w_norm : ‖w‖ = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have ht : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (2 / 3 : ℝ) * (2 / 3) + (Real.sqrt 5 / 3) * (Real.sqrt 5 / 3) = 1
    nlinarith
  nlinarith [norm_nonneg w]

private def contact : Torus 3 :=
  ⟨![w, -w, -1], by
    intro i
    fin_cases i <;> simp [w_norm]⟩

private theorem evalPolynomial (z : Fin 3 → ℂ) :
    MvPolynomial.eval z firstExactPinnedPolynomial =
      1 + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 4 * (z 0 + z 0 * z 1 + z 1 * z 2 - z 2) := by
  classical
  have h (i : Fin 35) : (asFinsupp (exponent i)).prod (fun j e => z j ^ e) =
      ∏ j, z j ^ exponent i j := by
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (z j))]
    simp only [asFinsupp_apply]
  rw [firstExactPinnedPolynomial, map_sum]
  simp_rw [MvPolynomial.eval_monomial, h]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, exponent, coefficient]
  ring

private theorem contact_eval :
    ‖MvPolynomial.eval contact.val firstExactPinnedPolynomial‖ = Real.sqrt (448 / 3) := by
  rw [evalPolynomial]
  change ‖1 + w ^ 2 + (-w) ^ 2 + (-1 : ℂ) ^ 2 + 4 * (w + w * -w + -w * -1 - -1)‖ = _
  have he : 1 + w ^ 2 + (-w) ^ 2 + (-1 : ℂ) ^ 2 + 4 * (w + w * -w + -w * -1 - -1) =
      (⟨104 / 9, 16 * Real.sqrt 5 / 9⟩ : ℂ) := by
    apply Complex.ext <;>
      norm_num [w, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [he]
  have hn : ‖(⟨104 / 9, 16 * Real.sqrt 5 / 9⟩ : ℂ)‖ ^ 2 = 448 / 3 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [← Real.sqrt_sq (norm_nonneg (⟨104 / 9, 16 * Real.sqrt 5 / 9⟩ : ℂ)), hn]

theorem firstExactPinnedPolynomial_torus_lower :
    ENNReal.ofReal (Real.sqrt (448 / 3)) ≤ torusNorm firstExactPinnedPolynomial := by
  rw [← contact_eval]
  exact le_iSup (fun z : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval z.val firstExactPinnedPolynomial‖) contact

theorem firstExactPinnedPolynomial_level_four_of_certificate (cert : ValidCertificate) :
    pinnedNorm 4 firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) := by
  apply le_antisymm (firstExactPinnedPolynomial_level_four_le_of_certificate cert)
  exact firstExactPinnedPolynomial_torus_lower.trans
    ((torusNorm_le_polydiskNorm _).trans
      ((polydiskNorm_le_schurAglerNorm _).trans (schurAglerNorm_le_pinnedNorm _
        (firstExactPinnedPolynomial_degree.trans (by decide)))))


private def smallerIndex (i : Fin 10) : Fin 20 := ⟨i.val, by omega⟩

private theorem exponent_shift_three : ∀ (k : Fin 3) (i : Fin 10),
    exponent (initialIndex (thirdShift k i)) =
      exponent (initialIndex (smallerIndex i)) + coordinate k := by
  decide +kernel

private def thirdIndex (i : Fin 20) : DegreeBall 3 3 :=
  ⟨exponent (initialIndex i), initial_degree i⟩

private theorem thirdInputDegree (i : Fin 10) :
    degree (exponent (initialIndex (smallerIndex i))) < 3 := by
  exact Nat.lt_succ_of_le (coefficient_small_degree i)

private def thirdInputIndex (i : Fin 10) : PinnedInput 3 3 :=
  ⟨thirdIndex (smallerIndex i), thirdInputDegree i⟩

private theorem thirdCoverTable :
    ∀ x y z : Fin 4, x.val + y.val + z.val ≤ 3 →
      ∃ i : Fin 20, exponent (initialIndex i) = ![x.val, y.val, z.val] := by
  decide +kernel

private theorem inputCoverTable :
    ∀ x y z : Fin 3, x.val + y.val + z.val ≤ 2 →
      ∃ i : Fin 10, exponent (initialIndex (smallerIndex i)) = ![x.val, y.val, z.val] := by
  decide +kernel

private theorem thirdIndex_surj : Function.Surjective thirdIndex := by
  intro a
  have hd : a.val 0 + a.val 1 + a.val 2 ≤ 3 := by
    simpa [degree, Fin.sum_univ_succ, add_assoc] using a.property
  let x : Fin 4 := ⟨a.val 0, by omega⟩
  let y : Fin 4 := ⟨a.val 1, by omega⟩
  let z : Fin 4 := ⟨a.val 2, by omega⟩
  obtain ⟨i, hi⟩ := thirdCoverTable x y z hd
  refine ⟨i, Subtype.ext (hi.trans ?_)⟩
  funext j
  fin_cases j <;> rfl

private theorem inputIndex_surj : Function.Surjective thirdInputIndex := by
  intro a
  have hd : a.val.val 0 + a.val.val 1 + a.val.val 2 ≤ 2 := by
    exact Nat.lt_succ_iff.mp (by simpa [degree, Fin.sum_univ_succ, add_assoc] using a.property)
  let x : Fin 3 := ⟨a.val.val 0, by omega⟩
  let y : Fin 3 := ⟨a.val.val 1, by omega⟩
  let z : Fin 3 := ⟨a.val.val 2, by omega⟩
  obtain ⟨i, hi⟩ := inputCoverTable x y z hd
  refine ⟨i, Subtype.ext (Subtype.ext (hi.trans ?_))⟩
  funext j
  fin_cases j <;> rfl

private def thirdEquiv : Fin 20 ≃ DegreeBall 3 3 :=
  Equiv.ofBijective thirdIndex
    ⟨fun i j h => by
      have he := exponent_distinct (initialIndex i) (initialIndex j)
        (congrArg (fun a : DegreeBall 3 3 => a.val) h)
      exact Fin.ext (congrArg (fun a : Fin 35 => a.val) he), thirdIndex_surj⟩

private def thirdInputEquiv : Fin 10 ≃ PinnedInput 3 3 :=
  Equiv.ofBijective thirdInputIndex
    ⟨fun i j h => by
      have he := exponent_distinct (initialIndex (smallerIndex i)) (initialIndex (smallerIndex j))
        (congrArg (fun a : PinnedInput 3 3 => a.val.val) h)
      exact Fin.ext (congrArg (fun a : Fin 35 => a.val) he), inputIndex_surj⟩

private theorem thirdEquiv_apply (i : Fin 20) : thirdEquiv i = thirdIndex i := rfl

private theorem thirdInputEquiv_apply (i : Fin 10) :
    (thirdInputEquiv i).val = thirdEquiv (smallerIndex i) := rfl

private theorem thirdEquiv_shift (i : Fin 10) (k : Fin 3) :
    pinnedStepIndex (thirdInputEquiv i) k = thirdEquiv (thirdShift k i) := by
  apply Subtype.ext
  change exponent (initialIndex (smallerIndex i)) + coordinate k =
    exponent (initialIndex (thirdShift k i))
  exact (exponent_shift_three k i).symm

private theorem thirdEquiv_zero : thirdEquiv 0 = constantIndex 3 3 := by
  apply Subtype.ext
  change exponent 0 = 0
  decide +kernel

private def complexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => A i j

private theorem complexPSD_of_realPSD {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (complexMatrix A).PosSemidef := by
  let W := hA.sqrt
  let B := complexMatrix W
  have hh : Wᴴ = W := hA.posSemidef_sqrt.isHermitian
  have he : B * Bᴴ = complexMatrix A := by
    ext i j
    have h : (W * Wᴴ) i j = A i j := by rw [hh, hA.sqrt_mul_self]
    have hc := congrArg (fun t : ℝ => (t : ℂ)) h
    simpa [B, complexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] using hc
  exact he ▸ Matrix.posSemidef_self_mul_conjTranspose B

private def normalizedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  complexMatrix ((1 / 100000 : ℝ) • realMatrix A)

private theorem normalizedMatrix_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : (realMatrix A).PosSemidef) : (normalizedMatrix A).PosSemidef :=
  complexPSD_of_realPSD (realPSD_smul hA (by norm_num))

private def lowerGram : Gram 3 3 :=
  (normalizedMatrix levelThreeGram).submatrix thirdEquiv.symm thirdEquiv.symm

private theorem lowerGram_entry (i j : Fin 20) :
    lowerGram (thirdEquiv i) (thirdEquiv j) = normalizedMatrix levelThreeGram i j := by
  simp [lowerGram]

private theorem lowerGram_pinned (cert : ValidCertificate) : IsPinnedGram lowerGram := by
  rw [isPinnedGram_iff]
  refine ⟨(normalizedMatrix_psd cert.level_three_psd).submatrix _, ?_, fun k => ?_⟩
  · rw [← thirdEquiv_zero, lowerGram_entry]
    change (((1 / 100000 : ℝ) * (levelThreeGram 0 0 : ℝ) : ℝ) : ℂ) = (1 : ℂ)
    have h : levelThreeGram 0 0 = 100000 := by decide +kernel
    norm_num [h]
  · have he : (pinnedDefect lowerGram k).submatrix thirdInputEquiv thirdInputEquiv =
        normalizedMatrix (thirdDefect k) := by
      ext i j
      rw [Matrix.submatrix_apply, pinnedDefect_entry, thirdEquiv_shift, thirdEquiv_shift,
        thirdInputEquiv_apply, thirdInputEquiv_apply]
      rw [lowerGram_entry, lowerGram_entry]
      simp [normalizedMatrix, complexMatrix, thirdDefect, smallerIndex, realMatrix, mul_sub]
    exact (Matrix.posSemidef_submatrix_equiv thirdInputEquiv).mp
      (he.symm ▸ normalizedMatrix_psd (cert.thirdDefect_psd k))

private theorem lowerPolynomialVector (i : Fin 20) :
    polynomialVector 3 firstExactPinnedPolynomial (thirdEquiv i) = (coefficient (initialIndex i) : ℂ) := by
  classical
  simp only [polynomialVector_apply, firstExactPinnedPolynomial, MvPolynomial.coeff_sum, thirdEquiv_apply]
  rw [Finset.sum_eq_single (initialIndex i)]
  · rw [MvPolynomial.coeff_monomial, if_pos]
    rfl
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    apply hj
    exact exponent_distinct j (initialIndex i) (Finsupp.equivFunOnFinite.symm.injective h)
  · simp

private def c3 (i : Fin 20) : ℤ := coefficient (initialIndex i)

private theorem lowerNumerator :
    c3 ⬝ᵥ (levelThreeGram *ᵥ c3) = 15128787 := by
  decide +kernel

private theorem lowerGram_objective :
    gramEnergy lowerGram (polynomialVector 3 firstExactPinnedPolynomial) = 15128787 / 100000 := by
  classical
  let x := polynomialVector 3 firstExactPinnedPolynomial
  unfold gramEnergy
  change (∑ i : DegreeBall 3 3, star (x i) * ∑ j, lowerGram i j * x j).re = _
  have he : (∑ i : DegreeBall 3 3, star (x i) * ∑ j, lowerGram i j * x j) =
      ∑ i : Fin 20, star (x (thirdEquiv i)) *
        ∑ j : Fin 20, lowerGram (thirdEquiv i) (thirdEquiv j) * x (thirdEquiv j) := by
    calc
      _ = ∑ i : Fin 20, star (x (thirdEquiv i)) * ∑ j : DegreeBall 3 3,
          lowerGram (thirdEquiv i) j * x j :=
        (thirdEquiv.sum_comp (fun a => star (x a) * ∑ b, lowerGram a b * x b)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [thirdEquiv.sum_comp (fun b => lowerGram (thirdEquiv i) b * x b)]
  rw [he]
  simp only [x, lowerPolynomialVector, lowerGram_entry]
  have hr := congrArg (fun t : ℤ => (t : ℝ)) lowerNumerator
  simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul] at hr
  simp only [normalizedMatrix, complexMatrix, realMatrix, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, ← Complex.ofReal_intCast, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  calc
    _ = 1 / 100000 * ∑ i : Fin 20, (c3 i : ℝ) * ∑ j : Fin 20,
        (levelThreeGram i j : ℝ) * (c3 j : ℝ) := by
      simp only [c3, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hr]; norm_num

theorem firstExactPinnedPolynomial_level_three_lower_of_certificate (cert : ValidCertificate) :
    ENNReal.ofReal (Real.sqrt (15128787 / 100000)) ≤ pinnedNorm 3 firstExactPinnedPolynomial := by
  rw [← lowerGram_objective]
  exact le_iSup (fun G : {G : Gram 3 3 // IsPinnedGram G} =>
    ENNReal.ofReal (Real.sqrt (gramEnergy G.val (polynomialVector 3 firstExactPinnedPolynomial))))
    ⟨lowerGram, lowerGram_pinned cert⟩

/-- The displayed semidefinite certificate conditions imply that level four
is the first exact pinned test for this polynomial. -/
theorem firstExactPinnedPolynomial_level_four_exact_of_certificate (cert : ValidCertificate) :
    torusNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    polydiskNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    schurAglerNorm firstExactPinnedPolynomial = ENNReal.ofReal (Real.sqrt (448 / 3)) ∧
    pinnedNorm 4 firstExactPinnedPolynomial < pinnedNorm 3 firstExactPinnedPolynomial ∧
    pinnedNorm 3 firstExactPinnedPolynomial ≤ pinnedNorm 2 firstExactPinnedPolynomial := by
  have ht := firstExactPinnedPolynomial_torus_lower
  have htd := torusNorm_le_polydiskNorm firstExactPinnedPolynomial
  have hds := polydiskNorm_le_schurAglerNorm firstExactPinnedPolynomial
  have hs := schurAglerNorm_le_pinnedNorm firstExactPinnedPolynomial
    (firstExactPinnedPolynomial_degree.trans (by decide : 2 ≤ 4))
  rw [firstExactPinnedPolynomial_level_four_of_certificate cert] at hs
  refine ⟨le_antisymm (htd.trans (hds.trans hs)) ht,
    le_antisymm (hds.trans hs) (ht.trans htd), le_antisymm hs (ht.trans (htd.trans hds)), ?_,
    pinnedNorm_antitone _ (by decide) firstExactPinnedPolynomial_degree⟩
  rw [firstExactPinnedPolynomial_level_four_of_certificate cert]
  apply lt_of_lt_of_le _ (firstExactPinnedPolynomial_level_three_lower_of_certificate cert)
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.sqrt (15128787 / 100000))).mpr
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end
end Tridisk.FiniteMoments
