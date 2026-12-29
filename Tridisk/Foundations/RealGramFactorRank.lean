import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-! A positive semidefinite real matrix admits a Gram factor whose number of
columns is its rank and which has a left inverse. -/

namespace Tridisk

open scoped Matrix

theorem exists_fullColumnFactor_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    ∃ F : Matrix ι (Fin K.rank) ℝ, ∃ G : Matrix (Fin K.rank) ι ℝ,
      K = F * Fᴴ ∧ G * F = 1 := by
  classical
  let ev := hK.isHermitian.eigenvalues
  let U : Matrix ι ι ℝ := hK.isHermitian.eigenvectorUnitary
  let I := {i // ev i ≠ 0}
  have hcard : K.rank = Fintype.card I := hK.isHermitian.rank_eq_card_non_zero_eigs
  let e : Fin K.rank ≃ I := (finCongr hcard).trans (Fintype.equivFin I).symm
  let f (i : Fin K.rank) : ι := (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let P : Matrix ι (Fin K.rank) ℝ := fun i j => if i = f j then 1 else 0
  let a (j : Fin K.rank) : ℝ := Real.sqrt (ev (f j))
  have ha (j : Fin K.rank) : a j ≠ 0 :=
    (Real.sqrt_pos.mpr ((hK.eigenvalues_nonneg (f j)).lt_of_ne (e j).property.symm)).ne'
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [hf.eq_iff]
  have hPdiag : P * Matrix.diagonal (fun j => a j * a j) * Pᴴ = Matrix.diagonal ev := by
    ext i k
    have hentry : (P * Matrix.diagonal (fun j => a j * a j) * Pᴴ) i k =
        ∑ j : Fin K.rank, (if i = f j then 1 else 0) * (ev (f j)) *
          (if k = f j then 1 else 0) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, P, a]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.mul_self_sqrt (hK.eigenvalues_nonneg (f j))]
    rw [hentry]
    by_cases hz : ev i = 0
    · rw [Matrix.diagonal_apply]
      simp only [hz, ite_self]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : i = f j
      · rw [← hj, hz]; simp
      · simp [hj]
    · let j := e.symm ⟨i, hz⟩
      have hj : f j = i := congrArg Subtype.val (e.apply_symm_apply (⟨i, hz⟩ : I))
      rw [Finset.sum_eq_single j]
      · simp [hj, Matrix.diagonal_apply, eq_comm]
      · intro l _ hl
        have hne : i ≠ f l := fun h => hl (hf (h.symm.trans hj.symm))
        simp [hne]
      · simp
  have hU : Uᴴ * U = 1 := by
    exact (Matrix.mem_unitaryGroup_iff').mp (SetLike.coe_mem hK.isHermitian.eigenvectorUnitary)
  have hdiag : K = U * Matrix.diagonal ev * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose] using hK.isHermitian.spectral_theorem
  let F := U * P * Matrix.diagonal a
  let G := Matrix.diagonal (fun j => (a j)⁻¹) * Pᴴ * Uᴴ
  have haH : (Matrix.diagonal a)ᴴ = Matrix.diagonal a :=
    (Matrix.isHermitian_diagonal a).eq
  refine ⟨F, G, ?_, ?_⟩
  · conv_lhs => rw [hdiag, ← hPdiag]
    simp only [F, Matrix.conjTranspose_mul, haH]
    simp only [Matrix.mul_assoc, ← Matrix.diagonal_mul_diagonal]
  · have hinv : Matrix.diagonal (fun j => (a j)⁻¹) * Matrix.diagonal a = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [ha]
    simp only [G, F, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul, hinv]

end Tridisk
