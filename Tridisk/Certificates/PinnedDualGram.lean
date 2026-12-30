import Tridisk.Certificates.PinnedDualData
import Tridisk.FiniteMoments.PinnedGrade

/-! The real Gram of the ten listed pinned basis vectors meets the dual
certificate's block shift constraints. -/

namespace Tridisk.Certificates.PinnedDual

open Matrix Tridisk.FiniteMoments
open scoped BigOperators Matrix InnerProductSpace

def certificateExponent : Fin 10 → Exponent 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 0, 0],
    ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

theorem certificateExponent_degree : ∀ i, degree (certificateExponent i) ≤ 2 := by
  decide +kernel

theorem certificateExponent_distinct :
    ∀ i j : Fin 10, certificateExponent i = certificateExponent j → i = j := by
  decide +kernel

theorem certificateExponent_initial_degree :
    ∀ i, degree (certificateExponent (initialIndex i)) ≤ 1 := by
  decide +kernel

theorem certificateExponent_shift :
    ∀ k i, certificateExponent (shiftedIndex k i) =
      certificateExponent (initialIndex i) + coordinate k := by
  decide +kernel

def certificateIndex (i : Fin 10) : DegreeBall 3 2 :=
  ⟨certificateExponent i, certificateExponent_degree i⟩

theorem certificateIndex_injective : Function.Injective certificateIndex :=
  fun i j h => certificateExponent_distinct i j (congrArg Subtype.val h)

theorem certificateIndex_zero : certificateIndex 0 = constantIndex 3 2 := by
  apply Subtype.ext
  decide +kernel

noncomputable def realFamilyGram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) : Matrix ι ι ℝ := fun i j => (⟪v i, v j⟫_ℂ).re

theorem realFamilyGram_form {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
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

theorem realFamilyGram_psd {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E) : (realFamilyGram v).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    change (⟪v j, v i⟫_ℂ).re = (⟪v i, v j⟫_ℂ).re
    exact inner_re_symm (𝕜 := ℂ) (v j) (v i)
  · rw [realFamilyGram_form]
    exact sq_nonneg _

theorem placement_pullback (f : Fin 4 → Fin 10) (G : Matrix (Fin 10) (Fin 10) ℝ) :
    (placement ℝ f)ᵀ * G * placement ℝ f = G.submatrix f f := by
  classical
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, placement, ite_mul, mul_ite,
    Matrix.submatrix_apply]

variable {G : Gram 3 2}

noncomputable def pinnedRealGram (hG : IsPinnedGram G) : Matrix (Fin 10) (Fin 10) ℝ :=
  realFamilyGram fun i => pinnedBasis hG (certificateIndex i)

theorem pinnedRealGram_unit (hG : IsPinnedGram G) : pinnedRealGram hG 0 0 = 1 := by
  simp [pinnedRealGram, realFamilyGram, certificateIndex_zero, hG.unitConstant]

noncomputable def pinnedInitialBasis (hG : IsPinnedGram G) (i : Fin 4) : pinnedGrade hG 1 :=
  ⟨pinnedBasis hG (certificateIndex (initialIndex i)),
    pinnedBasis_mem_grade hG _ (certificateExponent_initial_degree i)⟩

theorem pinnedShift_initialBasis (hG : IsPinnedGram G) (k : Fin 3) (i : Fin 4) :
    (pinnedShift hG 1 (by decide) k (pinnedInitialBasis hG i)).val =
      pinnedBasis hG (certificateIndex (shiftedIndex k i)) := by
  rw [pinnedInitialBasis, pinnedShift_basis hG (show 1 < 2 by decide) k _
    (certificateExponent_initial_degree i)]
  congr 1
  exact Subtype.ext (certificateExponent_shift k i).symm

theorem pinnedRealGram_defect (hG : IsPinnedGram G) (k : Fin 3) :
    ((placement ℝ initialIndex)ᵀ * pinnedRealGram hG * placement ℝ initialIndex -
      (placement ℝ (shiftedIndex k))ᵀ * pinnedRealGram hG *
        placement ℝ (shiftedIndex k)).PosSemidef := by
  rw [placement_pullback, placement_pullback]
  change (realFamilyGram (fun i => pinnedBasis hG (certificateIndex (initialIndex i))) -
    realFamilyGram (fun i => pinnedBasis hG (certificateIndex (shiftedIndex k i)))).PosSemidef
  refine ⟨(realFamilyGram_psd _).1.sub (realFamilyGram_psd _).1, fun x => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, realFamilyGram_form, realFamilyGram_form]
  let v : pinnedGrade hG 1 := ∑ i : Fin 4, (x i : ℂ) • pinnedInitialBasis hG i
  have hv : v.val = ∑ i : Fin 4, (x i : ℂ) • pinnedBasis hG (certificateIndex (initialIndex i)) := by
    simp [v, pinnedInitialBasis]
  have hs : (pinnedShift hG 1 (by decide) k v).val =
      ∑ i : Fin 4, (x i : ℂ) • pinnedBasis hG (certificateIndex (shiftedIndex k i)) := by
    change (pinnedGrade hG 2).subtype ((pinnedShift hG 1 (by decide) k) v) = _
    simp only [v, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change (x i : ℂ) • (pinnedShift hG 1 (by decide) k (pinnedInitialBasis hG i)).val = _
    rw [pinnedShift_initialBasis]
  rw [← hv, ← hs]
  change 0 ≤ ‖v‖ ^ 2 - ‖pinnedShift hG 1 (by decide) k v‖ ^ 2
  have hb := (pinnedShift hG 1 (by decide) k).le_opNorm v
  have hc := pinnedShift_norm_le hG (show 1 < 2 by decide) k
  have he : ‖pinnedShift hG 1 (by decide) k v‖ ≤ ‖v‖ :=
    hb.trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) he _)

end Tridisk.Certificates.PinnedDual

