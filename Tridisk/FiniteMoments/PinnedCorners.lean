import Tridisk.FiniteMoments.CoefficientMoments
import Tridisk.FiniteMoments.PinnedCornerPolarization
import Tridisk.FiniteMoments.PinnedGrade
import Tridisk.FiniteMoments.PinnedMaximum
import Tridisk.MixedDegree.HomogeneousLift

/-!
# Quadratic corners in the two-degree pinned test

The original coordinates are partial contractive shifts from grade one to
grade two. For the pinned coordinate, use the inclusion of these grades.
All resulting second moments are symmetric.
-/

namespace Tridisk.FiniteMoments

open scoped ENNReal ComplexOrder
open MvPolynomial

variable {d : ℕ} {G : Gram d 2}

private def pinExponent (i : Fin (d + 1)) : Exponent d :=
  Fin.cases 0 coordinate i

private theorem pinExponent_degree_le (i : Fin (d + 1)) : degree (pinExponent i) ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [pinExponent]

private def firstIndex (i : Fin (d + 1)) : DegreeBall d 2 :=
  ⟨pinExponent i, (pinExponent_degree_le i).trans (by decide)⟩

private def secondIndex (i j : Fin (d + 1)) : DegreeBall d 2 :=
  ⟨pinExponent i + pinExponent j,
    by rw [degree_add]; exact Nat.add_le_add (pinExponent_degree_le i) (pinExponent_degree_le j)⟩

private noncomputable def pinInput (hG : IsPinnedGram G) (i : Fin (d + 1)) :
    pinnedGrade hG 1 :=
  ⟨pinnedBasis hG (firstIndex i), pinnedBasis_mem_grade hG _ (pinExponent_degree_le i)⟩

private noncomputable def pinInclusion (hG : IsPinnedGram G) :
    pinnedGrade hG 1 →L[ℂ] pinnedGrade hG 2 :=
  (Submodule.inclusion (pinnedGrade_mono hG (show 1 ≤ 2 by decide))).mkContinuous 1
    (fun x => by
      change ‖x.val‖ ≤ 1 * ‖x.val‖
      rw [one_mul])

private noncomputable def pinShift (hG : IsPinnedGram G) (i : Fin (d + 1)) :
    pinnedGrade hG 1 →L[ℂ] pinnedGrade hG 2 :=
  Fin.cases (pinInclusion hG) (pinnedShift hG 1 (by decide)) i

private theorem pinShift_norm_le (hG : IsPinnedGram G) (i : Fin (d + 1)) :
    ‖pinShift hG i‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change ‖pinInclusion hG‖ ≤ 1
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact pinnedShift_norm_le hG (by decide) j

private theorem pinInput_norm_le (hG : IsPinnedGram G) (i : Fin (d + 1)) :
    ‖pinInput hG i‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change ‖pinnedUnit hG‖ ≤ 1
    simp
  · let x : pinnedGrade hG 0 := ⟨pinnedUnit hG, pinnedUnit_mem_grade hG 0⟩
    have hx : ‖x‖ = 1 := pinnedUnit_norm hG
    let S := pinnedShift hG 0 (by decide) j
    have hval : S x = pinInput hG j.succ := by
      apply Subtype.ext
      change ((pinnedShift hG 0 (by decide) j)
        ⟨pinnedBasis hG (constantIndex d 2), _⟩).val = _
      rw [pinnedShift_basis (j := 0) hG (by decide) j (constantIndex d 2) (by simp [constantIndex])]
      change pinnedBasis hG _ = pinnedBasis hG _
      congr 1
      apply Subtype.ext
      simp [pinExponent, constantIndex, firstIndex]
    rw [← hval]
    exact (S.le_opNorm x).trans (by rw [hx, mul_one]; exact pinnedShift_norm_le hG (by decide) j)

private theorem pinShift_input (hG : IsPinnedGram G) (i j : Fin (d + 1)) :
    (pinShift hG i (pinInput hG j)).val = pinnedBasis hG (secondIndex i j) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · change pinnedBasis hG (firstIndex j) = pinnedBasis hG (secondIndex 0 j)
    congr 1
    apply Subtype.ext
    simp [secondIndex, firstIndex, pinExponent]
  · change (pinnedShift hG 1 (by decide) k (pinInput hG j)).val = _
    rw [pinInput, pinnedShift_basis hG (by decide) k (firstIndex j) (pinExponent_degree_le j)]
    congr 1
    apply Subtype.ext
    simp [secondIndex, firstIndex, pinExponent, add_comm]

private theorem pinShift_symmetric (hG : IsPinnedGram G) (i j : Fin (d + 1)) :
    pinShift hG i (pinInput hG j) = pinShift hG j (pinInput hG i) := by
  apply Subtype.ext
  rw [pinShift_input, pinShift_input]
  congr 1
  exact Subtype.ext (add_comm ..)

private noncomputable def exponentFinsupp (a : Exponent d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private theorem exponentFinsupp_add (a b : Exponent d) :
    exponentFinsupp (a+b) = exponentFinsupp a + exponentFinsupp b := by
  ext j
  simp [exponentFinsupp]

private theorem pinLift_X_monomial (i : Fin (d + 1)) :
    pinLift (X i) = monomial (exponentFinsupp (pinExponent i)) 1 := by
  classical
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : exponentFinsupp (pinExponent (0 : Fin (d + 1))) = 0 := by
      ext j
      simp [pinExponent, exponentFinsupp]
    simp [h]
  · have h : exponentFinsupp (pinExponent j.succ) = Finsupp.single j 1 := by
      ext k
      simp [pinExponent, exponentFinsupp, coordinate, Finsupp.single_apply, eq_comm]
    rw [pinLift_X_succ, h]
    rfl

private theorem pinLift_pair_moment (hG : IsPinnedGram G) (i j : Fin (d + 1)) :
    polynomialMomentLinear hG.posSemidef (pinLift (X i * X j)) =
      (pinShift hG i (pinInput hG j)).val := by
  classical
  rw [map_mul, pinLift_X_monomial, pinLift_X_monomial, MvPolynomial.monomial_mul, one_mul,
    ← exponentFinsupp_add, pinShift_input, polynomialMomentLinear_apply, pinnedBasis]
  exact congrArg ((gramKernel G).mkQ) (polynomialVector_monomial (secondIndex i j) 1)

private theorem pinLift_quadratic_moment (hG : IsPinnedGram G)
    (A : Fin (d + 1) → Fin (d + 1) → ℂ) :
    pinnedMomentVector hG (pinLift (quadraticPolynomial A)) =
      (∑ i, ∑ j, A i j • pinShift hG i (pinInput hG j) : pinnedGrade hG 2).val := by
  change polynomialMomentLinear hG.posSemidef (pinLift (quadraticPolynomial A)) = _
  rw [map_quadraticPolynomial]
  have H (i j : Fin (d + 1)) := pinLift_pair_moment hG i j
  simp only [map_mul] at H
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, H]

/-- Bounding a pinned quadratic moment by the free homogeneous operator norm.
This statement is used without interpreting the added coordinate as a
contraction acting on the original middle space. -/
theorem pinnedMomentVector_pinLift_quadratic_le (hG : IsPinnedGram G)
    (A : Fin (d + 1) → Fin (d + 1) → ℂ) :
    ENNReal.ofReal ‖pinnedMomentVector hG (pinLift (quadraticPolynomial A))‖ ≤
      schurAglerNorm (quadraticPolynomial A) := by
  rw [pinLift_quadratic_moment]
  exact partial_corner_le_quadratic_schurAglerNorm A (pinShift hG) (pinInput hG)
    (pinShift_norm_le hG) (pinInput_norm_le hG) (pinShift_symmetric hG)

/-- The same second-moment argument for a homogeneous quadratic uses no
additional coordinate. -/
theorem pinnedMomentVector_quadratic_le (hG : IsPinnedGram G)
    (A : Fin d → Fin d → ℂ) :
    ENNReal.ofReal ‖pinnedMomentVector hG (quadraticPolynomial A)‖ ≤
      schurAglerNorm (quadraticPolynomial A) := by
  have h : pinnedMomentVector hG (quadraticPolynomial A) =
      (∑ i, ∑ j, A i j • pinShift hG i.succ (pinInput hG j.succ) : pinnedGrade hG 2).val := by
    change polynomialMomentLinear hG.posSemidef (quadraticPolynomial A) = _
    have ha : quadraticPolynomial A = ∑ i, ∑ j, A i j • (X i * X j) := by
      simp only [quadraticPolynomial, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [ha]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
    have H (i j : Fin d) := pinLift_pair_moment hG i.succ j.succ
    simp only [map_mul, pinLift_X_succ] at H
    simp only [H]
  rw [h]
  exact partial_corner_le_quadratic_schurAglerNorm A (fun i => pinShift hG i.succ)
    (fun j => pinInput hG j.succ) (fun i => pinShift_norm_le hG i.succ)
    (fun i => pinInput_norm_le hG i.succ) (fun i j => pinShift_symmetric hG i.succ j.succ)

theorem pinnedMomentVector_le_homogeneousLift (hG : IsPinnedGram G) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) :
    ENNReal.ofReal ‖pinnedMomentVector hG p‖ ≤ schurAglerNorm (homogeneousLift p) := by
  obtain ⟨A, _, hA⟩ := exists_symmetric_homogeneousLift p hp
  simpa only [hA, pinLift_homogeneousLift] using pinnedMomentVector_pinLift_quadratic_le hG A

/-- The two-degree pinned upper test is exact on homogeneous quadratics. -/
theorem pinnedNorm_two_eq_schurAglerNorm_of_homogeneous (p : Polynomial d)
    (hp : p.IsHomogeneous 2) : pinnedNorm 2 p = schurAglerNorm p := by
  apply le_antisymm _ (schurAglerNorm_le_pinnedNorm p hp.totalDegree_le)
  obtain ⟨A, _, rfl⟩ := exists_symmetric_quadraticPolynomial p hp
  obtain ⟨G, hG, h⟩ := pinnedNorm_attains 2 (quadraticPolynomial A)
  rw [h]
  exact pinnedMomentVector_quadratic_le hG A

/-- The two-degree pinned upper test is bounded by the free homogeneous norm
of the lift, with no equality asserted for general quadratics. -/
theorem pinnedNorm_two_le_homogeneousLift (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    pinnedNorm 2 p ≤ schurAglerNorm (homogeneousLift p) := by
  obtain ⟨G, hG, h⟩ := pinnedNorm_attains 2 p
  rw [h]
  exact pinnedMomentVector_le_homogeneousLift hG p hp

end Tridisk.FiniteMoments
