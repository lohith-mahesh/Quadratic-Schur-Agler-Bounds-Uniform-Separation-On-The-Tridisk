import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! The real and imaginary parts of a complex symmetric unitary are
commuting real symmetric matrices. -/

namespace Tridisk

open scoped Matrix

theorem balanced_symmetric_unitary_commutes {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℂ) (hS : S.IsSymm) (hU : S * Sᴴ = 1) :
    (S.map Complex.re).IsSymm ∧ (S.map Complex.im).IsSymm ∧
    Commute (S.map Complex.re) (S.map Complex.im) := by
  refine ⟨hS.map _, hS.map _, ?_⟩
  show S.map Complex.re * S.map Complex.im = S.map Complex.im * S.map Complex.re
  ext i j
  have hs (k : Fin d) : S j k = S k j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M k j) hS
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i j).im) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, ← sub_eq_add_neg, hs] at h
  have hz : ((1 : Matrix (Fin d) (Fin d) ℂ) i j).im = 0 := by
    by_cases h' : i = j
    · subst j; simp
    · simp [Matrix.one_apply, h']
  simp only [hz, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  simp only [Matrix.mul_apply, Matrix.map_apply]
  linear_combination -h

end Tridisk
