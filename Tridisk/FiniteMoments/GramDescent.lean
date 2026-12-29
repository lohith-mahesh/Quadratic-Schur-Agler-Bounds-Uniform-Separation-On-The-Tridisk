import Tridisk.FiniteMoments.TruncatedShifts
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Finite moment Gram descent

The positive semidefinite form may be singular. Its null vectors are exactly
the kernel of the matrix linear map, and every truncated shift preserves that
kernel if the Gram shift defects are positive semidefinite.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder

abbrev Gram (d N : ℕ) := Matrix (DegreeBall d N) (DegreeBall d N) ℂ
abbrev Vectors (d N : ℕ) := DegreeBall d N → ℂ

variable {d N : ℕ}

def constantIndex (d N : ℕ) : DegreeBall d N :=
  ⟨0, by simp⟩

private noncomputable def coordinates : Coefficients ℂ d N ≃ₗ[ℂ] Vectors d N :=
  Finsupp.linearEquivFunOnFinite ℂ ℂ (DegreeBall d N)

noncomputable def vectorShift (N : ℕ) (i : Fin d) : Vectors d N →ₗ[ℂ] Vectors d N :=
  coordinates.toLinearMap.comp ((shiftLinear ℂ N i).comp coordinates.symm.toLinearMap)

noncomputable def shiftMatrix (N : ℕ) (i : Fin d) : Gram d N := by
  classical
  exact LinearMap.toMatrix' (vectorShift N i)

@[simp] theorem shiftMatrix_mulVec (i : Fin d) (x : Vectors d N) :
    shiftMatrix N i *ᵥ x = vectorShift N i x := by
  classical
  simp [shiftMatrix, ← Matrix.toLin'_apply]

/-- The upper-left value and the contractive-shift conditions of Proposition 2.1. -/
structure IsFeasibleGram (G : Gram d N) : Prop where
  posSemidef : G.PosSemidef
  unitConstant : G (constantIndex d N) (constantIndex d N) = 1
  shiftDefect : ∀ i : Fin d, (G - (shiftMatrix N i)ᴴ * G * shiftMatrix N i).PosSemidef

noncomputable def gramEnergy (G : Gram d N) (x : Vectors d N) : ℝ :=
  (star x ⬝ᵥ G *ᵥ x).re

noncomputable def gramKernel (G : Gram d N) : Submodule ℂ (Vectors d N) :=
  LinearMap.ker G.mulVecLin

theorem gramEnergy_nonneg {G : Gram d N} (hG : G.PosSemidef) (x : Vectors d N) :
    0 ≤ gramEnergy G x :=
  hG.re_dotProduct_nonneg x

theorem gramEnergy_eq_zero_iff {G : Gram d N} (hG : G.PosSemidef) (x : Vectors d N) :
    gramEnergy G x = 0 ↔ x ∈ gramKernel G := by
  change (star x ⬝ᵥ G *ᵥ x).re = 0 ↔ G *ᵥ x = 0
  rw [← hG.dotProduct_mulVec_zero_iff x]
  constructor
  · intro h
    exact Complex.ext (by simpa using h)
      (by simpa using (Complex.nonneg_iff.mp (hG.2 x)).2.symm)
  · intro h
    simp [h]

theorem gramEnergy_vectorShift_le {G : Gram d N} (hG : IsFeasibleGram G)
    (i : Fin d) (x : Vectors d N) :
    gramEnergy G (vectorShift N i x) ≤ gramEnergy G x := by
  let S := shiftMatrix N i
  have h : 0 ≤ (star x ⬝ᵥ (G - Sᴴ * G * S) *ᵥ x).re :=
    (hG.shiftDefect i).re_dotProduct_nonneg x
  have form : star x ⬝ᵥ (Sᴴ * G * S) *ᵥ x = star (S *ᵥ x) ⬝ᵥ G *ᵥ (S *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, form] at h
  simpa [gramEnergy, S] using sub_nonneg.mp h


theorem vectorShift_preserves_gramKernel {G : Gram d N} (hG : IsFeasibleGram G)
    (i : Fin d) : gramKernel G ≤ (gramKernel G).comap (vectorShift N i) := by
  intro x hx
  change vectorShift N i x ∈ gramKernel G
  rw [← gramEnergy_eq_zero_iff hG.posSemidef] at hx ⊢
  exact le_antisymm ((gramEnergy_vectorShift_le hG i x).trans_eq hx)
    (gramEnergy_nonneg hG.posSemidef _)

abbrev GramSpace (G : Gram d N) := Vectors d N ⧸ gramKernel G

noncomputable def quotientShift {G : Gram d N} (hG : IsFeasibleGram G) (i : Fin d) :
    GramSpace G →ₗ[ℂ] GramSpace G :=
  (gramKernel G).mapQ (gramKernel G) (vectorShift N i) (vectorShift_preserves_gramKernel hG i)

@[simp] theorem quotientShift_mk {G : Gram d N} (hG : IsFeasibleGram G)
    (i : Fin d) (x : Vectors d N) :
    quotientShift hG i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (vectorShift N i x) := by
  rfl

theorem quotientShift_commute {G : Gram d N} (hG : IsFeasibleGram G) (i j : Fin d) :
    (quotientShift hG i).comp (quotientShift hG j) =
      (quotientShift hG j).comp (quotientShift hG i) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (gramKernel G).mkQ_surjective x
  change quotientShift hG i (quotientShift hG j (Submodule.Quotient.mk a)) =
    quotientShift hG j (quotientShift hG i (Submodule.Quotient.mk a))
  simp only [quotientShift_mk]
  have hv := LinearMap.congr_fun (shiftLinear_commute (N := N) ℂ i j)
    ((coordinates (d := d) (N := N)).symm a)
  have hv' : vectorShift N i (vectorShift N j a) = vectorShift N j (vectorShift N i a) := by
    simpa only [vectorShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using congrArg (coordinates (d := d) (N := N)) hv
  rw [hv']


noncomputable def quotientShiftProduct {G : Gram d N} (hG : IsFeasibleGram G) :
    List (Fin d) → GramSpace G →ₗ[ℂ] GramSpace G
  | [] => LinearMap.id
  | i :: w => (quotientShift hG i).comp (quotientShiftProduct hG w)

theorem quotientShiftProduct_mk {G : Gram d N} (hG : IsFeasibleGram G)
    (w : List (Fin d)) (x : Vectors d N) :
    quotientShiftProduct hG w (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (coordinates (shiftProduct ℂ N w (coordinates.symm x))) := by
  induction w with
  | nil => simp [quotientShiftProduct, shiftProduct]
  | cons i w ih =>
    simp only [quotientShiftProduct, LinearMap.comp_apply, ih, quotientShift_mk,
      vectorShift, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, shiftProduct]

theorem quotientShiftProduct_eq_zero {G : Gram d N} (hG : IsFeasibleGram G)
    (w : List (Fin d)) (h : N < w.length) : quotientShiftProduct hG w = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := (gramKernel G).mkQ_surjective x
  rw [← ha, Submodule.mkQ_apply, quotientShiftProduct_mk, shiftProduct_eq_zero ℂ w h]
  simp

theorem gramEnergy_congr {G : Gram d N} (hG : G.PosSemidef) {x y : Vectors d N}
    (h : x - y ∈ gramKernel G) : gramEnergy G x = gramEnergy G y := by
  have hxy : G *ᵥ x = G *ᵥ y := by
    change G *ᵥ (x - y) = 0 at h
    exact sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub] using h)
  have hxyStar : star x ᵥ* G = star y ᵥ* G := by
    simpa only [Matrix.star_mulVec, hG.isHermitian.eq] using congrArg star hxy
  unfold gramEnergy
  rw [hxy, Matrix.dotProduct_mulVec, hxyStar, ← Matrix.dotProduct_mulVec]

/-- The squared Gram seminorm is well-defined on the quotient. -/
noncomputable def quotientEnergy {G : Gram d N} (hG : G.PosSemidef) :
    GramSpace G → ℝ :=
  Quotient.lift (gramEnergy G) fun _ _ h =>
    gramEnergy_congr hG ((gramKernel G).quotientRel_def.mp h)

@[simp] theorem quotientEnergy_mk {G : Gram d N} (hG : G.PosSemidef) (x : Vectors d N) :
    quotientEnergy hG (Submodule.Quotient.mk x) = gramEnergy G x :=
  rfl

theorem quotientEnergy_eq_zero_iff {G : Gram d N} (hG : G.PosSemidef) (x : GramSpace G) :
    quotientEnergy hG x = 0 ↔ x = 0 := by
  obtain ⟨a, ha⟩ := (gramKernel G).mkQ_surjective x
  rw [← ha, Submodule.mkQ_apply, quotientEnergy_mk, gramEnergy_eq_zero_iff hG,
    Submodule.Quotient.mk_eq_zero]

theorem quotientEnergy_shift_le {G : Gram d N} (hG : IsFeasibleGram G) (i : Fin d)
    (x : GramSpace G) : quotientEnergy hG.posSemidef (quotientShift hG i x) ≤
      quotientEnergy hG.posSemidef x := by
  obtain ⟨a, ha⟩ := (gramKernel G).mkQ_surjective x
  simpa [← ha, Submodule.mkQ_apply] using gramEnergy_vectorShift_le hG i a

theorem quotientEnergy_nonneg {G : Gram d N} (hG : G.PosSemidef) (x : GramSpace G) :
    0 ≤ quotientEnergy hG x := by
  obtain ⟨a, ha⟩ := (gramKernel G).mkQ_surjective x
  simpa [← ha, Submodule.mkQ_apply] using gramEnergy_nonneg hG a

noncomputable def constantVector (d N : ℕ) : Vectors d N := by
  classical
  exact Pi.single (constantIndex d N) 1

theorem quotientEnergy_constant {G : Gram d N} (hG : IsFeasibleGram G) :
    quotientEnergy hG.posSemidef (Submodule.Quotient.mk (constantVector d N)) = 1 := by
  classical
  simp [gramEnergy, constantVector, ← Pi.single_star, Matrix.mulVec_single_one,
    single_one_dotProduct, hG.unitConstant]

end Tridisk.FiniteMoments
