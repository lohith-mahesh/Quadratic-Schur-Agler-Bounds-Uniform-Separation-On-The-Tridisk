import Tridisk.FiniteMoments.PinnedGram
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Nested Gram grades and partially defined shifts

Multiplication by a coordinate descends from padded coefficients to the
subspaces of the ambient Gram Hilbert space with bounded degree.
-/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace

variable {d N j : ℕ} {G : Gram d N}

private noncomputable def quotientGradeMap (hG : IsPinnedGram G) (j : ℕ) :
    gradeCoefficients d N j →ₗ[ℂ] GramHilbert hG.posSemidef :=
  (gramKernel G).mkQ.comp (gradeCoefficients d N j).subtype

noncomputable def pinnedGrade (hG : IsPinnedGram G) (j : ℕ) :
    Submodule ℂ (GramHilbert hG.posSemidef) :=
  LinearMap.range (quotientGradeMap hG j)

theorem pinnedGrade_mem_iff (hG : IsPinnedGram G) (j : ℕ) (y : GramHilbert hG.posSemidef) :
    y ∈ pinnedGrade hG j ↔
      ∃ x : gradeCoefficients d N j, (gramKernel G).mkQ x.val = y := Iff.rfl

noncomputable def pinnedGradeMk (hG : IsPinnedGram G) (x : gradeCoefficients d N j) :
    pinnedGrade hG j :=
  ⟨(gramKernel G).mkQ x.val, ⟨x, rfl⟩⟩

@[simp] theorem pinnedGradeMk_val (hG : IsPinnedGram G) (x : gradeCoefficients d N j) :
    (pinnedGradeMk hG x).val = (gramKernel G).mkQ x.val := rfl

theorem pinnedGradeMk_surjective (hG : IsPinnedGram G) (j : ℕ) :
    Function.Surjective (pinnedGradeMk hG (j := j)) := by
  intro y
  obtain ⟨x, hx⟩ := (pinnedGrade_mem_iff hG j y).mp y.property
  exact ⟨x, Subtype.ext hx⟩

theorem pinnedGrade_mono (hG : IsPinnedGram G) {j k : ℕ} (hjk : j ≤ k) :
    pinnedGrade hG j ≤ pinnedGrade hG k := by
  intro y hy
  obtain ⟨x, hx⟩ := (pinnedGrade_mem_iff hG j y).mp hy
  exact ⟨⟨x.val, fun a ha => x.property a (hjk.trans_lt ha)⟩, hx⟩

theorem single_mem_gradeCoefficients (a : DegreeBall d N) (ha : degree a.val ≤ j) :
    letI := Classical.decEq (DegreeBall d N)
    Pi.single a (1 : ℂ) ∈ gradeCoefficients d N j := by
  classical
  intro b hb
  have hab : b ≠ a := fun h => (not_lt_of_ge ha) (h ▸ hb)
  simp [Pi.single_apply, hab]

theorem pinnedBasis_mem_grade (hG : IsPinnedGram G) (a : DegreeBall d N)
    (ha : degree a.val ≤ j) : pinnedBasis hG a ∈ pinnedGrade hG j := by
  classical
  exact ⟨⟨Pi.single a 1, single_mem_gradeCoefficients a ha⟩, rfl⟩

theorem pinnedUnit_mem_grade (hG : IsPinnedGram G) (j : ℕ) :
    pinnedUnit hG ∈ pinnedGrade hG j :=
  pinnedBasis_mem_grade hG (constantIndex d N) (by simp [constantIndex])

theorem pinnedMomentVector_mem_grade (hG : IsPinnedGram G) (p : Polynomial d)
    (hp : p.totalDegree ≤ j) : pinnedMomentVector hG p ∈ pinnedGrade hG j :=
  ⟨⟨polynomialVector N p, polynomialVector_mem_grade p hp⟩, rfl⟩

theorem vectorShift_mem_gradeCoefficients (i : Fin d) (x : gradeCoefficients d N j) :
    vectorShift N i x.val ∈ gradeCoefficients d N (j+1) := by
  classical
  intro b hb
  have hx := sum_coefficient_singles x.val
  rw [← hx, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : j < degree a.val
  · simp [x.property a ha]
  · simp only [map_smul, Pi.basisFun_apply, vectorShift_single]
    by_cases had : degree (a.val + coordinate i) ≤ N
    · rw [advance, dif_pos had]
      have hab : b ≠ (⟨a.val + coordinate i, had⟩ : DegreeBall d N) := by
        intro heq
        subst b
        simp only [degree_add, degree_coordinate] at hb
        omega
      simp [Pi.single_apply, hab]
    · rw [advance, dif_neg had]
      simp

theorem vectorShift_comp_comm (i k : Fin d) (x : Vectors d N) :
    vectorShift N i (vectorShift N k x) = vectorShift N k (vectorShift N i x) := by
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (DegreeBall d N)
  change e (shiftLinear ℂ N i (e.symm (e (shiftLinear ℂ N k (e.symm x))))) =
    e (shiftLinear ℂ N k (e.symm (e (shiftLinear ℂ N i (e.symm x)))))
  simp only [LinearEquiv.symm_apply_apply]
  exact congrArg e (LinearMap.congr_fun (shiftLinear_commute ℂ i k) (e.symm x))

private noncomputable def shiftGradeCoefficients (j : ℕ) (i : Fin d) :
    gradeCoefficients d N j →ₗ[ℂ] gradeCoefficients d N (j+1) :=
  ((vectorShift N i).comp (gradeCoefficients d N j).subtype).codRestrict
    (gradeCoefficients d N (j+1)) (vectorShift_mem_gradeCoefficients i)

private theorem shiftGradeCoefficients_apply (i : Fin d) (x : gradeCoefficients d N j) :
    (shiftGradeCoefficients j i x).val = vectorShift N i x.val := rfl

private theorem quotientGradeMap_kernel_shift (hG : IsPinnedGram G) (hj : j < N) (i : Fin d) :
    LinearMap.ker (quotientGradeMap hG j) ≤
      LinearMap.ker ((quotientGradeMap hG (j+1)).comp (shiftGradeCoefficients j i)) := by
  intro x hx
  change Submodule.Quotient.mk x.val = (0 : GramSpace G) at hx
  change Submodule.Quotient.mk (vectorShift N i x.val) = (0 : GramSpace G)
  rw [Submodule.Quotient.mk_eq_zero, ← gramEnergy_eq_zero_iff hG.posSemidef] at hx ⊢
  exact le_antisymm ((hG.shiftEnergy i x.val (fun a ha => x.property a (hj.trans_le ha))).trans_eq hx)
    (gramEnergy_nonneg hG.posSemidef _)

private noncomputable def pinnedShiftLinear (hG : IsPinnedGram G) (j : ℕ) (hj : j < N)
    (i : Fin d) : pinnedGrade hG j →ₗ[ℂ] pinnedGrade hG (j+1) := by
  let F := quotientGradeMap hG j
  let S := shiftGradeCoefficients (d := d) (N := N) j i
  let A := (quotientGradeMap hG (j+1)).rangeRestrict.comp S
  have hker : LinearMap.ker F ≤ LinearMap.ker A := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact quotientGradeMap_kernel_shift hG hj i hx
  exact (LinearMap.ker F).liftQ A hker |>.comp F.quotKerEquivRange.symm.toLinearMap

private theorem pinnedShiftLinear_mk (hG : IsPinnedGram G) (hj : j < N)
    (i : Fin d) (x : gradeCoefficients d N j) :
    pinnedShiftLinear hG j hj i (pinnedGradeMk hG x) =
      pinnedGradeMk hG (shiftGradeCoefficients j i x) := by
  let F := quotientGradeMap hG j
  let A := (quotientGradeMap hG (j+1)).rangeRestrict.comp (shiftGradeCoefficients j i)
  have hker : LinearMap.ker F ≤ LinearMap.ker A := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact quotientGradeMap_kernel_shift hG hj i hy
  change (LinearMap.ker F).liftQ A hker (F.quotKerEquivRange.symm (pinnedGradeMk hG x)) = _
  rw [show F.quotKerEquivRange.symm (pinnedGradeMk hG x) = (LinearMap.ker F).mkQ x from
    F.quotKerEquivRange_symm_apply_image x _]
  rfl

/-- Multiplication from one Gram grade into the next is contractive. -/
noncomputable def pinnedShift (hG : IsPinnedGram G) (j : ℕ) (hj : j < N)
    (i : Fin d) : pinnedGrade hG j →L[ℂ] pinnedGrade hG (j+1) :=
  (pinnedShiftLinear hG j hj i).mkContinuous 1 <| by
    intro y
    obtain ⟨x, rfl⟩ := pinnedGradeMk_surjective hG j y
    rw [one_mul, pinnedShiftLinear_mk]
    rw [Submodule.coe_norm, Submodule.coe_norm, pinnedGradeMk_val, pinnedGradeMk_val,
      shiftGradeCoefficients_apply]
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    simpa only [← pow_two, gramHilbert_norm_sq, Submodule.mkQ_apply, quotientEnergy_mk] using
      hG.shiftEnergy i x.val (fun a ha => x.property a (hj.trans_le ha))

theorem pinnedShift_norm_le (hG : IsPinnedGram G) (hj : j < N) (i : Fin d) :
    ‖pinnedShift hG j hj i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem pinnedShift_mk (hG : IsPinnedGram G) (hj : j < N) (i : Fin d)
    (x : gradeCoefficients d N j) :
    (pinnedShift hG j hj i (pinnedGradeMk hG x)).val =
      (gramKernel G).mkQ (vectorShift N i x.val) := by
  exact congrArg Subtype.val (pinnedShiftLinear_mk hG hj i x)

theorem pinnedShift_basis (hG : IsPinnedGram G) (hj : j < N) (i : Fin d)
    (a : DegreeBall d N) (ha : degree a.val ≤ j) :
    (pinnedShift hG j hj i ⟨pinnedBasis hG a, pinnedBasis_mem_grade hG a ha⟩).val =
      pinnedBasis hG ⟨a.val + coordinate i, by simp; omega⟩ := by
  classical
  rw [show (⟨pinnedBasis hG a, pinnedBasis_mem_grade hG a ha⟩ : pinnedGrade hG j) =
    pinnedGradeMk hG ⟨Pi.single a 1, single_mem_gradeCoefficients a ha⟩ from rfl, pinnedShift_mk]
  have H : degree (a.val + coordinate i) ≤ N := by simp; omega
  rw [vectorShift_single, advance, dif_pos H]
  rfl

theorem pinnedShift_commute (hG : IsPinnedGram G) (hj : j < N) (hk : j+1 < N)
    (i k : Fin d) (x : pinnedGrade hG j) :
    pinnedShift hG (j+1) hk i (pinnedShift hG j hj k x) =
      pinnedShift hG (j+1) hk k (pinnedShift hG j hj i x) := by
  obtain ⟨a, rfl⟩ := pinnedGradeMk_surjective hG j x
  have H (l : Fin d) : pinnedShift hG j hj l (pinnedGradeMk hG a) =
      pinnedGradeMk hG (shiftGradeCoefficients j l a) :=
    pinnedShiftLinear_mk hG hj l a
  apply Subtype.ext
  rw [H k, H i, pinnedShift_mk, pinnedShift_mk,
    shiftGradeCoefficients_apply, shiftGradeCoefficients_apply, vectorShift_comp_comm]

theorem pinnedShift_natural (hG : IsPinnedGram G) {j k : ℕ}
    (hj : j < N) (hk : k < N) (hjk : j ≤ k) (x : pinnedGrade hG j) (i : Fin d) :
    (pinnedShift hG k hk i ⟨x.val, pinnedGrade_mono hG hjk x.property⟩).val =
      (pinnedShift hG j hj i x).val := by
  obtain ⟨a, rfl⟩ := pinnedGradeMk_surjective hG j x
  rw [show (⟨(pinnedGradeMk hG a).val, pinnedGrade_mono hG hjk
      (pinnedGradeMk hG a).property⟩ : pinnedGrade hG k) =
      pinnedGradeMk hG ⟨a.val, fun b hb => a.property b (hjk.trans_lt hb)⟩ from rfl,
    pinnedShift_mk, pinnedShift_mk]

end Tridisk.FiniteMoments
