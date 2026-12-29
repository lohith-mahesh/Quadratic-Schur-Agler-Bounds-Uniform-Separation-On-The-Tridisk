import Tridisk.Foundations.QuadraticVariational
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.StarOrdered

/-! The real block score and positive semidefinite Gram matrices associated to
complex column pairings. -/

namespace Tridisk

open scoped Matrix
open ComplexConjugate

abbrev RealGramIndex (d : ℕ) := Sum (Fin d) (Fin d)

private noncomputable def realColumns {d : ℕ} {ι : Type*}
    (u : Fin d → ι → ℂ) : Matrix ι (RealGramIndex d) ℝ :=
  fun k i => match i with
    | .inl i => (u i k).re
    | .inr i => (u i k).im

/-- Gram matrix of the real and imaginary parts of the columns. -/
noncomputable def realGram {d : ℕ} {ι : Type*} [Fintype ι]
    (u : Fin d → ι → ℂ) : Matrix (RealGramIndex d) (RealGramIndex d) ℝ :=
  (realColumns u)ᴴ * realColumns u

theorem realGram_posSemidef {d : ℕ} {ι : Type*} [Fintype ι] (u : Fin d → ι → ℂ) :
    (realGram u).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (realColumns u)

private theorem realGram_apply {d : ℕ} {ι : Type*} [Fintype ι] (u : Fin d → ι → ℂ)
    (i j : RealGramIndex d) :
    realGram u i j = ∑ k, realColumns u k i * realColumns u k j := by
  simp [realGram, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The sum of the two diagonal entries for a coordinate is its squared column norm. -/
theorem realGram_diagonal {d : ℕ} {ι : Type*} [Fintype ι]
    (u : Fin d → ι → ℂ) (i : Fin d) :
    realGram u (.inl i) (.inl i) + realGram u (.inr i) (.inr i) = ∑ k, ‖u i k‖ ^ 2 := by
  rw [realGram_apply, realGram_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [realColumns, Complex.sq_norm, Complex.normSq_apply]

theorem realGram_abs_le_one {d : ℕ} {ι : Type*} [Fintype ι] (u : Fin d → ι → ℂ)
    (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) (i j : RealGramIndex d) :
    |realGram u i j| ≤ 1 := by
  have nonneg (k : RealGramIndex d) : 0 ≤ realGram u k k := by
    rw [realGram_apply]
    exact Finset.sum_nonneg (fun l _ => mul_self_nonneg (realColumns u l k))
  have upper (k : RealGramIndex d) : realGram u k k ≤ 1 := by
    rcases k with k | k
    · exact (le_add_of_nonneg_right (nonneg (.inr k))).trans ((realGram_diagonal u k).trans_le (hu k))
    · exact (le_add_of_nonneg_left (nonneg (.inl k))).trans ((realGram_diagonal u k).trans_le (hu k))
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => realColumns u k i)
    (fun k => realColumns u k j)
  simp only [pow_two, ← realGram_apply] at h
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, pow_two, pow_two, one_mul]
  exact h.trans (by simpa using mul_le_mul (upper i) (upper j) (nonneg j) zero_le_one)

/-- Fold the four blocks of the real matrix pairing into one sum over the
original coordinate indices. -/
noncomputable def realGramScore {d : ℕ} (A : Fin d → Fin d → ℂ)
    (K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ) : ℝ :=
  ∑ i, ∑ j, ((A i j).re * (K (.inl i) (.inl j) - K (.inr i) (.inr j)) -
    (A i j).im * (K (.inl i) (.inr j) + K (.inr i) (.inl j)))

theorem realGramScore_eq_re_pairing {d : ℕ} {ι : Type} [Fintype ι]
    (A : Fin d → Fin d → ℂ) (u : Fin d → ι → ℂ) :
    realGramScore A (realGram u) = (quadraticPairing A u).re := by
  unfold realGramScore quadraticPairing
  simp only [Complex.re_sum, Complex.mul_re, Complex.im_sum, Complex.mul_im, realGram_apply,
    realColumns]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- The real factor of the coefficient matrix, in real/imaginary block order. -/
def quadraticBlock {d : ℕ} (A : Fin d → Fin d → ℂ) :
    Matrix (RealGramIndex d) (RealGramIndex d) ℝ
  | .inl i, .inl j => (A i j).re
  | .inl i, .inr j => -(A i j).im
  | .inr i, .inl j => -(A i j).im
  | .inr i, .inr j => -(A i j).re

theorem realGramScore_eq_trace {d : ℕ} (A : Fin d → Fin d → ℂ)
    {K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ} (hK : K.IsHermitian) :
    realGramScore A K = Matrix.trace (quadraticBlock A * K) := by
  have hsymm (i j : RealGramIndex d) : K j i = K i j := by
    have h := congrArg (fun M : Matrix (RealGramIndex d) (RealGramIndex d) ℝ => M i j) hK
    simpa [Matrix.conjTranspose_apply] using h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsymm, Fintype.sum_sum_type, quadraticBlock,
    realGramScore, Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul, mul_add, mul_sub,
    Finset.sum_neg_distrib]
  ring

/-- A real positive semidefinite matrix splits into real and imaginary columns. -/
theorem exists_realGram_of_posSemidef {d : ℕ}
    {K : Matrix (RealGramIndex d) (RealGramIndex d) ℝ} (hK : K.PosSemidef) :
    ∃ u : Fin d → RealGramIndex d → ℂ, realGram u = K := by
  classical
  let R := hK.sqrt
  let u (i : Fin d) (k : RealGramIndex d) : ℂ := ⟨R k (.inl i), R k (.inr i)⟩
  have hu : realColumns u = R := by
    ext k i
    rcases i with i | i <;> rfl
  refine ⟨u, ?_⟩
  rw [realGram, hu]
  have hR : Rᴴ = R := hK.posSemidef_sqrt.isHermitian
  rw [hR]
  exact hK.sqrt_mul_self

end Tridisk
