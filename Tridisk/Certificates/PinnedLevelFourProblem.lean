import Tridisk.Certificates.PinnedLevelFourData
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-! The finite moment data and the four positive-semidefiniteness
conditions that suffice for the degree-four pinned calculation. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix
open scoped Matrix

def realMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => A i j

theorem realPSD_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hs : A j i = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.1.eq i) j
    simp [Matrix.conjTranspose_apply, hs]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg hr (hA.2 x)

private theorem thirdShift_bound :
    ∀ (k : Fin 3) (i : Fin 10), (shift k ⟨i.val, by omega⟩).val < 20 := by
  decide +kernel

def thirdShift (k : Fin 3) (i : Fin 10) : Fin 20 :=
  ⟨(shift k ⟨i.val, by omega⟩).val, thirdShift_bound k i⟩

def thirdDefect (k : Fin 3) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j => levelThreeGram ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ -
    levelThreeGram (thirdShift k i) (thirdShift k j)

def upperBlock (k : Fin 3) : Matrix (Fin 20) (Fin 20) ℤ :=
  ![block0, block1, block2] k

def coefficient (i : Fin 35) : ℤ :=
  if h : i.val < 10 then (![1, 4, 0, -4, 1, 4, 0, 1, 4, 1] : Fin 10 → ℤ) ⟨i.val, h⟩ else 0

def initialIndex (i : Fin 20) : Fin 35 := ⟨i.val, by omega⟩

def placement (R : Type*) [Zero R] [One R] (f : Fin 20 → Fin 35) :
    Matrix (Fin 35) (Fin 20) R :=
  fun i j => if i = f j then 1 else 0

noncomputable def upperDual (k : Fin 3) : Matrix (Fin 20) (Fin 20) ℝ :=
  (upperDen : ℝ)⁻¹ • realMatrix (upperBlock k)

/-- The exact primal unit and objective are checked in the bridge theorem.
Its remaining hypotheses are the semidefiniteness conditions:
the level-three Gram and its three defects, and the level-four dual blocks and
residual. -/
structure ValidCertificate : Prop where
  level_three_psd : (realMatrix levelThreeGram).PosSemidef
  thirdDefect_psd : ∀ k : Fin 3, (realMatrix (thirdDefect k)).PosSemidef
  upperDual_psd : ∀ k : Fin 3, (upperDual k).PosSemidef
  dual_residual_psd :
    ((448 / 3 : ℝ) • diagonal (Pi.single (0 : Fin 35) (1 : ℝ)) -
      vecMulVec (fun i => (coefficient i : ℝ)) (fun i => (coefficient i : ℝ)) +
      ∑ k : Fin 3, (placement ℝ (shift k) * upperDual k * (placement ℝ (shift k))ᵀ -
        placement ℝ initialIndex * upperDual k * (placement ℝ initialIndex)ᵀ)).PosSemidef

end Tridisk.Certificates.PinnedLevelFour
