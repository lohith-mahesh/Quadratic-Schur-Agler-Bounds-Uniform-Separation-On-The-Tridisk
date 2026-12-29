import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Common orthonormal eigenvectors for the real and imaginary parts of
the complex symmetric unitary on the balanced plane. -/

namespace Tridisk

open Module.End Module

set_option maxHeartbeats 800000

/-- Commuting symmetric real operators have a common orthonormal basis. -/
theorem exists_common_orthonormalBasis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A B : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAB : Commute A B) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
      (a c : Fin (finrank ℝ E) → ℝ),
      ∀ i, A (b i) = a i • b i ∧ B (b i) = c i • b i := by
  classical
  let V (t : ℝ × ℝ) : Submodule ℝ E := eigenspace A t.2 ⊓ eigenspace B t.1
  have hV : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB
  have horth : OrthogonalFamily ℝ (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB
  let basis (p : ℝ × ℝ) := stdOrthonormalBasis ℝ (V p)
  let b := hV.collectedBasis (fun p => (basis p).toBasis)
  letI : Finite (Σ p, Fin (finrank ℝ (V p))) := b.linearIndependent.finite
  letI := Fintype.ofFinite (Σ p, Fin (finrank ℝ (V p)))
  have hb : Orthonormal ℝ b :=
    DirectSum.IsInternal.collectedBasis_orthonormal horth hV (fun p => (basis p).orthonormal)
  let ob := b.toOrthonormalBasis hb
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let index (i : Fin (finrank ℝ E)) := (e.symm i).1
  refine ⟨ob.reindex e, fun i => (index i).2, fun i => (index i).1, fun i => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  have h : b (e.symm i) ∈ V (index i) := hV.collectedBasis_mem (fun p => (basis p).toBasis) (e.symm i)
  simp only [ob, Basis.coe_toOrthonormalBasis]
  exact ⟨mem_eigenspace_iff.mp h.1, mem_eigenspace_iff.mp h.2⟩

end Tridisk
