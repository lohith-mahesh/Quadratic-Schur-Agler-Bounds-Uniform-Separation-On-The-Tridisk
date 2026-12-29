import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.BigOperators.Intervals

/-! Symmetric perturbations in a real factor space. -/

namespace Tridisk

open scoped Matrix

private abbrev Triangle (r : ℕ) := (j : Fin r) × Set.Iic j

private theorem card_triangle_twice (r : ℕ) : 2 * Fintype.card (Triangle r) = r * (r + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_Iic, Fin.card_Iic]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul] at *
    omega

private def triangleMatrix {r : ℕ} (x : Triangle r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => if h : i ≤ j then x ⟨j, ⟨i, Set.mem_Iic.mpr h⟩⟩
    else x ⟨i, ⟨j, Set.mem_Iic.mpr (le_of_not_ge h)⟩⟩

private theorem triangleMatrix_hermitian {r : ℕ} (x : Triangle r → ℝ) :
    (triangleMatrix x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, triangleMatrix]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_neg (not_le_of_gt h), dif_pos h.le]
  · rfl
  · rw [dif_pos h.le, dif_neg (not_le_of_gt h)]

private theorem triangleMatrix_injective {r : ℕ} :
    Function.Injective (@triangleMatrix r) := by
  intro x y h
  funext a
  rcases a with ⟨j, i, hij⟩
  have h' := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M i j) h
  simpa [triangleMatrix, Set.mem_Iic.mp hij] using h'

/-- More symmetric degrees of freedom than constraints give a nonzero
Hermitian perturbation in the kernel of a linear measurement map. -/
theorem exists_hermitian_perturbation {r d : ℕ}
    (L : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Fin d → ℝ))
    (h : d < r * (r + 1) / 2) :
    ∃ D : Matrix (Fin r) (Fin r) ℝ, D ≠ 0 ∧ D.IsHermitian ∧ L D = 0 := by
  let T : (Triangle r → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    { toFun := triangleMatrix
      map_add' := fun x y => by ext i j; by_cases h : i ≤ j <;> simp [triangleMatrix, h]
      map_smul' := fun a x => by ext i j; by_cases h : i ≤ j <;> simp [triangleMatrix, h] }
  let E := L.comp T
  have hn : ¬ Function.Injective E := by
    intro he
    have hc := LinearMap.finrank_le_finrank_of_injective he
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
    have ht := card_triangle_twice r
    omega
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨T (x - y), ?_, triangleMatrix_hermitian (x - y), ?_⟩
  · intro hz
    apply hne
    apply sub_eq_zero.mp
    apply triangleMatrix_injective (r := r)
    change T (x - y) = T 0
    simpa using hz
  · change E (x - y) = 0
    rw [map_sub, hxy, sub_self]

/-- The identity admits both signs of any sufficiently small symmetric
perturbation. The proof uses only the spectral theorem for real matrices. -/
theorem exists_posSemidef_identity_perturbations {r : ℕ}
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ((1 : Matrix (Fin r) (Fin r) ℝ) + t • D).PosSemidef ∧
      ((1 : Matrix (Fin r) (Fin r) ℝ) - t • D).PosSemidef := by
  let f := hD.eigenvalues
  let M := ∑ i, |f i|
  let U : Matrix (Fin r) (Fin r) ℝ := hD.eigenvectorUnitary
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  let t := (M + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (SetLike.coe_mem hD.eigenvectorUnitary)
  have hdiag : D = U * Matrix.diagonal f * Uᴴ := by
    simpa [U, f, Matrix.star_eq_conjTranspose] using hD.spectral_theorem
  have hd (s : ℝ) (hs : |s| = t) : (1 + s • D).PosSemidef := by
    have hnon (i : Fin r) : 0 ≤ 1 + s * f i := by
      have hi : |f i| ≤ M := Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
      have he := mul_le_mul_of_nonneg_left hi ht.le
      have he' : t * (M + 1) = 1 := inv_mul_cancel₀ (by linarith)
      have h := neg_abs_le (s * f i)
      rw [abs_mul, hs] at h
      linarith
    have hEq : 1 + s • D = U * Matrix.diagonal (fun i => 1 + s * f i) * Uᴴ := by
      have h' : Matrix.diagonal (fun i => 1 + s * f i) =
          1 + s • Matrix.diagonal f := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
      rw [h', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul,
        Matrix.smul_mul, ← hdiag]
    rw [hEq]
    exact (Matrix.PosSemidef.diagonal hnon).mul_mul_conjTranspose_same U
  refine ⟨t, ht, hd t (abs_of_pos ht), ?_⟩
  simpa [neg_smul, sub_eq_add_neg] using hd (-t) (by simp [abs_of_pos ht])


/-- The same dimension count for a pair of independent symmetric blocks. -/
theorem exists_paired_hermitian_perturbation {r s d : ℕ}
    (L : (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin s) (Fin s) ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (h : d < r * (r + 1) / 2 + s * (s + 1) / 2) :
    ∃ D : Matrix (Fin r) (Fin r) ℝ, ∃ E : Matrix (Fin s) (Fin s) ℝ,
      (D, E) ≠ 0 ∧ D.IsHermitian ∧ E.IsHermitian ∧ L (D, E) = 0 := by
  let T (k : ℕ) : (Triangle k → ℝ) →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    { toFun := triangleMatrix
      map_add' := fun x y => by ext i j; by_cases h : i ≤ j <;> simp [triangleMatrix, h]
      map_smul' := fun a x => by ext i j; by_cases h : i ≤ j <;> simp [triangleMatrix, h] }
  let U := (T r).prodMap (T s)
  let M := L.comp U
  have hn : ¬ Function.Injective M := by
    intro hinj
    have hc := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
    have hr := card_triangle_twice r
    have hs := card_triangle_twice s
    omega
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨T r (x.1-y.1), T s (x.2-y.2), ?_, triangleMatrix_hermitian _, triangleMatrix_hermitian _, ?_⟩
  · intro he
    apply hne
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply triangleMatrix_injective
      change T r (x.1-y.1) = T r 0
      simpa using congrArg Prod.fst he
    · apply sub_eq_zero.mp
      apply triangleMatrix_injective
      change T s (x.2-y.2) = T s 0
      simpa using congrArg Prod.snd he
  · change M (x-y) = 0
    rw [map_sub, hxy, sub_self]

end Tridisk
