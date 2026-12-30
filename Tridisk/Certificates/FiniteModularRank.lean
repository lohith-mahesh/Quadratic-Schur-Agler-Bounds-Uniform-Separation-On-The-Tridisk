import Tridisk.Certificates.ModularMatrixRank
import Mathlib.Data.Real.Basic

namespace Tridisk.Certificates

theorem finite103_rank_transfer (A : Matrix (Fin 20) (Fin 20) ℤ)
    (B : Matrix (Fin 20) (Fin 20) (ZMod 103))
    (h : A.map (Int.castRingHom (ZMod 103)) * B = 1) :
    A.det ≠ 0 := by
  letI : Nontrivial (ZMod 103) := ZMod.nontrivial_iff.mpr (by decide)
  have hm := congrArg (fun M : Matrix (Fin 20) (Fin 20) (ZMod 103) => M.det) h
  change (A.map (Int.castRingHom (ZMod 103)) * B).det = (1 : Matrix (Fin 20) (Fin 20) (ZMod 103)).det at hm
  rw [Matrix.det_mul, Matrix.det_one] at hm
  have hMapMod : A.map (Int.castRingHom (ZMod 103)) =
      A.map (fun x : ℤ => (x : ZMod 103)) := by
    exact Matrix.ext (fun i j => rfl)
  have hDetMod : (A.map (Int.castRingHom (ZMod 103))).det = (A.det : ZMod 103) :=
    (congrArg (fun M : Matrix (Fin 20) (Fin 20) (ZMod 103) => M.det) hMapMod).trans
      (Int.cast_det (R := ZMod 103) A).symm
  rw [hDetMod] at hm
  intro hz
  rw [hz, Int.cast_zero, zero_mul] at hm
  exact zero_ne_one hm

theorem integer_matrix_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [CharZero K]
    (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    Function.Injective (A.map (Int.castRingHom K)).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  change (A.map (fun x : ℤ => (x : K))).det ≠ 0
  rw [← Int.cast_det]
  exact fun hc => h (Int.cast_eq_zero.mp hc)

end Tridisk.Certificates
