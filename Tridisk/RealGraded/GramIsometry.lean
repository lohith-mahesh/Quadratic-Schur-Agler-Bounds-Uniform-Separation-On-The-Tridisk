import Tridisk.RealGraded.MatrixCompression
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-! Equal finite joint Grams identify the spans isometrically. An unused
orthogonal complement can be put into an extra coordinate summand. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix InnerProductSpace ComplexConjugate

noncomputable section

abbrev Euc (n : Type*) := EuclideanSpace ℂ n

def eucVec {n : Type*} (x : n → ℂ) : Euc n := (WithLp.equiv 2 _).symm x

@[simp] theorem eucVec_apply {n : Type*} (x : n → ℂ) (i : n) : eucVec x i = x i := rfl

private def joined_lin {n m : Type*} [Fintype n] [Fintype m] :
    (Euc m × Euc n) →ₗ[ℂ] Euc (m ⊕ n) where
  toFun x := eucVec (Sum.elim (fun i => x.1 i) (fun i => x.2 i))
  map_add' x y := by
    ext i
    rcases i with i | i <;> rfl
  map_smul' c x := by
    ext i
    rcases i with i | i <;> rfl

private theorem joined_sq {n m : Type*} [Fintype n] [Fintype m] (x : Euc m) (y : Euc n) :
    ‖joined_lin (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp [euc_sq, Fintype.sum_sum_type, joined_lin]

set_option maxHeartbeats 1200000

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq n] [DecidableEq m]

/-- A collection with the same Hermitian Gram is the isometric image of the
original collection, after adding zero columns on the target side. -/
theorem exists_gramIsometry (x : k → Euc n) (y : k → Euc m)
    (h : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) :
    ∃ J : Matrix (m ⊕ n) n ℂ, Jᴴ * J = 1 ∧
      ∀ i, J *ᵥ (fun j => x i j) = Sum.elim (fun j => y i j) 0 := by
  classical
  let A := Fintype.linearCombination ℂ x
  let B := Fintype.linearCombination ℂ y
  have hnorm (c : k → ℂ) : ‖A c‖ = ‖B c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he : ⟪A c, A c⟫_ℂ = ⟪B c, B c⟫_ℂ := by
      simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, h]
    have hr := congrArg Complex.re he
    change RCLike.re ⟪A c, A c⟫_ℂ = RCLike.re ⟪B c, B c⟫_ℂ at hr
    rwa [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hr
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    exact norm_eq_zero.mp (by simpa [hc] using (hnorm c).symm)
  let S := LinearMap.range A
  let L : S →ₗ[ℂ] Euc m := ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (c : k → ℂ) :
      L (A.rangeRestrict c) = B c := by
    change (LinearMap.ker A).liftQ B hker (A.quotKerEquivRange.symm ⟨A c, ⟨c, rfl⟩⟩) = B c
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hLnorm (v : S) : ‖L v‖ = ‖v‖ := by
    obtain ⟨c, hc⟩ := v.property
    have hv : v = A.rangeRestrict c := Subtype.ext hc.symm
    rw [hv, hL]
    exact (hnorm c).symm
  let P := S.orthogonalProjection
  let Q := Sᗮ.orthogonalProjection
  let F : Euc n →ₗ[ℂ] Euc (m ⊕ n) :=
    joined_lin.comp ((L.comp P.toLinearMap).prod (Sᗮ.subtype.comp Q.toLinearMap))
  have hF (v : Euc n) : ‖F v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖joined_lin (L (P v), (Q v : Euc n))‖ ^ 2 = ‖v‖ ^ 2
    rw [joined_sq, hLnorm]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection v S).symm
  have hFx (i : k) : F (x i) = eucVec (Sum.elim (fun j => y i j) 0) := by
    let c : k → ℂ := Pi.single i (1 : ℂ)
    have ha : A c = x i := by simp [A, c]
    have hb : B c = y i := by simp [B, c]
    have hh : P (x i) = A.rangeRestrict c := by
      rw [← ha]
      exact S.orthogonalProjection_mem_subspace_eq_self (A.rangeRestrict c)
    have hz : Q (x i) = 0 := by
      rw [← ha]
      exact Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
        (S.le_orthogonal_orthogonal (A.rangeRestrict c).property)
    change joined_lin (L (P (x i)), (Q (x i) : Euc n)) = _
    rw [hh, hL, hb, hz]
    rfl
  let J := Matrix.toEuclideanLin.symm F
  have hJ : Matrix.toEuclideanLin J = F := Matrix.toEuclideanLin.apply_symm_apply _
  have hact (v : Euc n) :
      F v = eucVec (J *ᵥ fun i => v i) := by
    rw [← hJ]
    exact Matrix.toEuclideanLin_apply J v
  have hlin : LinearMap.adjoint F ∘ₗ F = LinearMap.id := by
    exact congrArg ContinuousLinearMap.toLinearMap
      ((F.toContinuousLinearMap).norm_map_iff_adjoint_comp_self.mp hF)
  refine ⟨J, ?_, fun i => ?_⟩
  · apply Matrix.toEuclideanLin.injective
    ext1 v
    have h1 := congrArg (fun L : Euc n →ₗ[ℂ] Euc n => L v) hlin
    rw [← hJ, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
    change Matrix.toEuclideanLin Jᴴ (Matrix.toEuclideanLin J v) = v at h1
    simp only [Matrix.toEuclideanLin_apply] at h1 ⊢
    change eucVec ((Jᴴ * J) *ᵥ fun i => v i) = eucVec (1 *ᵥ fun i => v i)
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact h1
  · have he := (hact (x i)).symm.trans (hFx i)
    funext j
    exact congrFun (congrArg (fun v : Euc (m ⊕ n) => fun j => v j) he) j

end
end Tridisk.RealGraded
