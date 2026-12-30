import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An integer matrix whose reduction has a right inverse remains invertible
over a characteristic-zero field. The certificate checks one matrix product;
it does not expand the determinant. -/

namespace Tridisk.Certificates

theorem matrix_det_ne_zero_of_modular_rightInverse {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [CharZero K] {m : ℕ} [Nontrivial (ZMod m)]
    (A : Matrix n n ℤ) (B : Matrix n n (ZMod m))
    (h : A.map (Int.castRingHom (ZMod m)) * B = 1) :
    (A.map (Int.castRingHom K)).det ≠ 0 := by
  have hm := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hm
  change ((Int.castRingHom (ZMod m)).mapMatrix A).det * B.det = 1 at hm
  rw [← (Int.castRingHom (ZMod m)).map_det] at hm
  have hz : A.det ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at hm
    exact zero_ne_one hm
  change ((Int.castRingHom K).mapMatrix A).det ≠ 0
  rw [← (Int.castRingHom K).map_det]
  exact fun hzero => hz (Int.cast_eq_zero.mp hzero)

end Tridisk.Certificates
