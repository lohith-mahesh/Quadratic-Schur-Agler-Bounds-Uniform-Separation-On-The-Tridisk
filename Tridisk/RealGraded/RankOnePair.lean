import Tridisk.RealGraded.GradeDiagonal
import Tridisk.RealGraded.GradeMoments

/-! Two real rank-one Gram blocks admit a norm-one compression, using a
symmetric sign in the imaginary part of each scalar coordinate. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm ComplexOrder ComplexConjugate

noncomputable section

def signColumns (x y : Fin 3 → ℝ) (neg : Bool) : Fin 3 → Bool → ℂ :=
  fun i j => if j then (if neg then -(y i : ℂ) else (y i : ℂ)) else (x i : ℂ)

private def signSample (x y : Fin 3 → ℝ) (t : Bool) (i : Fin 3) : ℂ :=
  (x i : ℂ) + (if t then -1 else 1) * Complex.I * (y i : ℂ)

private def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem invSqrtTwo_mul : invSqrtTwo * invSqrtTwo = (1/2 : ℂ) := by
  have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold invSqrtTwo
  push_cast
  rw [← mul_inv, ← Complex.ofReal_mul, h]
  norm_num

private def signMap : Matrix Bool (Grade Bool) ℂ
  | t, .inr (.inl true) => (if t then -1 else 1) * Complex.I * invSqrtTwo
  | _, _ => invSqrtTwo

private theorem signMap_gram : gradeDiagonal (signMapᴴ * signMap) = 1 := by
  ext i j
  have hc : conj invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    try cases i <;> try cases j <;>
    simp [gradeDiagonal, grade, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      signMap, hc, Complex.conj_I, Matrix.one_apply] <;>
    ring_nf <;> simp [← pow_two, pow_two, invSqrtTwo_mul, Complex.I_mul_I]

theorem gradedNorm_rankOnePair {a : Type} [Fintype a] [DecidableEq a]
    (p : a → a → Polynomial 3) (x y : Fin 3 → ℝ)
    (hn : ∀ i, (x i)^2 + (y i)^2 ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r) :
    ‖gradedEval p (signColumns x y false) (signColumns x y true)‖ ≤ r := by
  have hc : conj invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  have hI := Complex.I_mul_I
  have hp' (t : Bool) : signSample x y t ∈ ClosedPolydisk 3 := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, one_pow]
    cases t <;>
      simp [signSample, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;>
      nlinarith only [hn i]
  simpa using graded_bound_from_moments p (signColumns x y false) (signColumns x y true)
    signMap signMap (signSample x y) hp' (B := 1) (by norm_num) hr hp
    (by rw [signMap_gram, sub_self]; exact .zero)
    (by rw [signMap_gram, sub_self]; exact .zero)
    (by rw [signMap_gram]; simp)
    (by intro i j; cases j <;>
      simp [signMap, signColumns, signSample, hc, Complex.conj_I, Fintype.sum_bool] <;>
      calc
        _ = _ := by
          ring_nf
          simp [← pow_two, pow_two, invSqrtTwo_mul, Complex.I_mul_I] <;> ring)
    (by intro i j; cases j <;>
      simp [signMap, signColumns, signSample, hc, Complex.conj_I, Fintype.sum_bool] <;>
      calc
        _ = _ := by
          ring_nf
          simp [← pow_two, pow_two, invSqrtTwo_mul, Complex.I_mul_I] <;> ring)
    (by intro i j
        simp [signMap, signColumns, signSample, hc, Complex.conj_I, Fintype.sum_bool]
        ring_nf
        simp [← pow_two, pow_two, invSqrtTwo_mul, Complex.I_mul_I] <;> ring)
    (by norm_num)

end
end Tridisk.RealGraded
