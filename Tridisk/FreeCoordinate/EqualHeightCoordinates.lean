import Tridisk.FreeCoordinate.EqualHeightCurve
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! The invertible three-coordinate derivative supplies the augmented
derivative needed by the equal-height implicit function theorem. -/

namespace Tridisk.FreeCoordinate

open Matrix

noncomputable def augmentedHeightEquiv (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A.det) (b : Fin 3 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
  let e := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) A hA
  ({ toFun := fun x => (e x.1 + x.2 • b,x.2)
     invFun := fun y => (e.symm (y.1-y.2 • b),y.2)
     left_inv := fun x => by simp
     right_inv := fun y => by simp
     map_add' := fun x y => by
       ext j <;> simp [add_smul] <;> ring
     map_smul' := fun t x => by
       ext j <;> simp [smul_add,smul_smul,mul_comm t] } :
       ((Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] ((Fin 3 → ℝ) × ℝ)).toContinuousLinearEquiv

theorem augmentedHeightEquiv_apply (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A.det) (b : Fin 3 → ℝ) (x : (Fin 3 → ℝ) × ℝ) :
    augmentedHeightEquiv A hA b x = (A *ᵥ x.1 + x.2 • b,x.2) := by
  change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) A x.1 +
    x.2 • b,x.2) = _
  rw [Matrix.toLin_eq_toLin']
  rfl

end Tridisk.FreeCoordinate
