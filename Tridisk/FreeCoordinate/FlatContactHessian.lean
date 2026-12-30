import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The exact angular second-moment matrix at the two real candidates of
Appendix B.3. The determinant vanishes at the prescribed rational parameter. -/

namespace Tridisk.FreeCoordinate

open Matrix

def flatParameter : ℚ := 532542600 / 21972823

def flatMomentOne (d : ℚ) : Fin 3 → ℚ := ![224, 584, 2 * d]

def flatMomentTwo (d : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![446, -225, -180], ![-225, 806, 180], ![-180, 180, 4 * d]]

/-- Half the scaled angular Hessian expressed as the first- and second-moment
combination for the coefficients after changing signs in the first two variables. -/
def flatHessianMatrix (d : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => flatMomentOne d i * flatMomentOne d j - (978 + d) * flatMomentTwo d i j

theorem flatHessianMatrix_symmetric (d : ℚ) (i j : Fin 3) :
    flatHessianMatrix d i j = flatHessianMatrix d j i := by
  fin_cases i <;> fin_cases j <;> simp [flatHessianMatrix, flatMomentOne, flatMomentTwo] <;> ring

theorem flatHessianMatrix_det (d : ℚ) :
    (flatHessianMatrix d).det = -8 * (d + 978) ^ 2 * (21972823 * d - 532542600) := by
  rw [Matrix.det_fin_three]
  simp [flatHessianMatrix, flatMomentOne, flatMomentTwo]
  ring

theorem flatHessianMatrix_flatParameter_det :
    (flatHessianMatrix flatParameter).det = 0 := by
  rw [flatHessianMatrix_det]
  norm_num [flatParameter]

def flatLeadingDet (d : ℚ) : ℚ :=
  (flatHessianMatrix d) 0 0 * (flatHessianMatrix d) 1 1 - (flatHessianMatrix d) 0 1 ^ 2

theorem flatLeadingDet_flatParameter_pos : 0 < flatLeadingDet flatParameter := by
  norm_num [flatLeadingDet, flatHessianMatrix, flatMomentOne, flatMomentTwo, flatParameter]

theorem flatHessian_firstPivot_neg : (flatHessianMatrix flatParameter) 0 0 < 0 := by
  norm_num [flatHessianMatrix, flatMomentOne, flatMomentTwo, flatParameter]

def nullTransverse (d : ℚ) : Fin 3 → ℚ :=
  let K := flatHessianMatrix d
  ![((K 0 1) * (K 1 2) - (K 1 1) * (K 0 2)) / flatLeadingDet d,
    ((K 0 1) * (K 0 2) - (K 0 0) * (K 1 2)) / flatLeadingDet d, 1]

theorem nullTransverse_flatParameter : (flatHessianMatrix flatParameter) *ᵥ
    nullTransverse flatParameter = 0 := by
  ext i
  fin_cases i <;> decide +kernel

theorem nullTransverse_last (d : ℚ) : nullTransverse d 2 = 1 := rfl

end Tridisk.FreeCoordinate
