import Tridisk.RealGraded.MiddleCompression
import Tridisk.Foundations.RealGramFactorRank

/-! Comparable linear Grams reduce to equal ones: add a factor of the
positive Gram difference in an orthogonal middle summand, only on the
smaller side. The mixed Gram does not change. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm

noncomputable section

def realColumnGram {d : ℕ} {n : Type*} [Fintype n] (u : Fin d → n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => ∑ k, u i k * u j k

def complexColumns {d : ℕ} {n : Type*} (u : Fin d → n → ℝ) : Fin d → n → ℂ :=
  fun i k => (u i k : ℂ)

theorem gram_difference_factor {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (hC : C.PosSemidef) : ∃ n, ∃ w : Fin d → Fin n → ℝ, realColumnGram w = C := by
  obtain ⟨F, _, hF, _⟩ := exists_fullColumnFactor_of_posSemidef hC
  refine ⟨C.rank, F, ?_⟩
  ext i j
  conv_rhs => rw [hF]
  simp [realColumnGram, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem realColumnGram_append {d : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    (u : Fin d → n → ℝ) (w : Fin d → m → ℝ) :
    realColumnGram (fun i => Sum.elim (u i) (w i)) = realColumnGram u + realColumnGram w := by
  ext i j
  simp [realColumnGram, Fintype.sum_sum_type]

@[simp] private theorem realColumnGram_zero {d : ℕ} {n : Type*} [Fintype n] :
    realColumnGram (fun (_ : Fin d) => (0 : n → ℝ)) = 0 := by
  ext i j
  simp [realColumnGram]

private theorem complexColumns_append {d : ℕ} {n m : Type*}
    (u : Fin d → n → ℝ) (w : Fin d → m → ℝ) :
    complexColumns (fun i => Sum.elim (u i) (w i)) =
      fun i => Sum.elim (complexColumns u i) (complexColumns w i) := by
  funext i k
  cases k <;> rfl

@[simp] private theorem complexColumns_zero {d : ℕ} {n : Type*} :
    complexColumns (fun (_ : Fin d) (_ : n) => 0) = fun _ _ => 0 := by
  funext i k
  simp [complexColumns]

variable {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]

private theorem gradedNorm_append_compression {m : Type} [Fintype m] [DecidableEq m]
    (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ) (w t : Fin 3 → m → ℂ)
    (h : ∀ i j, ∑ k, t i k * w j k = 0) :
    ‖gradedEval p u v‖ ≤
      ‖gradedEval p (fun i => Sum.elim (u i) (w i)) (fun i => Sum.elim (v i) (t i))‖ := by
  let J : Matrix (n ⊕ m) n ℂ := fun k j => match k with
    | .inl i => if i = j then 1 else 0
    | .inr _ => 0
  apply gradedNorm_middle_compression p J
  · ext i j
    simp [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.one_apply,
      ite_mul, mul_ite, eq_comm]
  · intro i
    funext j
    simp [J, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, Fintype.sum_sum_type, ite_mul]
  · intro i
    funext j
    simp [J, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_ite]
  · intro i j
    simp [Fintype.sum_sum_type, h]

/-- A comparison for balanced (equal-Gram) tuples suffices to compare every
tuple whose incoming and outgoing Grams are ordered. -/
theorem gradedNorm_of_comparable
    (p : a → a → Polynomial 3) {B : ℝ}
    (hequal : ∀ (m : Type) [Fintype m] [DecidableEq m] (U V : Fin 3 → m → ℝ),
      realColumnGram U = realColumnGram V →
      (∀ i, realColumnGram U i i ≤ 1) →
      (∀ i j, (∑ k, V i k * U j k) = ∑ k, V j k * U i k) →
      ‖gradedEval p (complexColumns U) (complexColumns V)‖ ≤ B)
    (u v : Fin 3 → n → ℝ)
    (hu : ∀ i, realColumnGram u i i ≤ 1) (hv : ∀ i, realColumnGram v i i ≤ 1)
    (hcomm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (hcomp : (realColumnGram u - realColumnGram v).PosSemidef ∨
      (realColumnGram v - realColumnGram u).PosSemidef) :
    ‖gradedEval p (complexColumns u) (complexColumns v)‖ ≤ B := by
  rcases hcomp with h | h
  · obtain ⟨m, w, hw⟩ := gram_difference_factor _ h
    let U (i : Fin 3) : n ⊕ Fin m → ℝ := Sum.elim (u i) 0
    let V (i : Fin 3) : n ⊕ Fin m → ℝ := Sum.elim (v i) (w i)
    have hgU : realColumnGram U = realColumnGram u := by
      rw [show U = _ from rfl, realColumnGram_append]
      simp only [realColumnGram_zero, add_zero]
    have hgV : realColumnGram V = realColumnGram u := by
      rw [show V = _ from rfl, realColumnGram_append, hw]
      abel
    have hcomm' (i j : Fin 3) : (∑ k, V i k * U j k) = ∑ k, V j k * U i k := by
      simpa [U, V, Fintype.sum_sum_type] using hcomm i j
    have hbound := @hequal (n ⊕ Fin m) _ _ U V (hgU.trans hgV.symm)
      (fun i => by rw [hgU]; exact hu i) hcomm'
    simp only [U, V, complexColumns_append, complexColumns_zero] at hbound
    exact (gradedNorm_append_compression p (complexColumns u) (complexColumns v)
      (fun _ _ => 0) (complexColumns w) (by simp)).trans hbound
  · obtain ⟨m, w, hw⟩ := gram_difference_factor _ h
    let U (i : Fin 3) : n ⊕ Fin m → ℝ := Sum.elim (u i) (w i)
    let V (i : Fin 3) : n ⊕ Fin m → ℝ := Sum.elim (v i) 0
    have hgU : realColumnGram U = realColumnGram v := by
      rw [show U = _ from rfl, realColumnGram_append, hw]
      abel
    have hgV : realColumnGram V = realColumnGram v := by
      rw [show V = _ from rfl, realColumnGram_append]
      simp only [realColumnGram_zero, add_zero]
    have hcomm' (i j : Fin 3) : (∑ k, V i k * U j k) = ∑ k, V j k * U i k := by
      simpa [U, V, Fintype.sum_sum_type] using hcomm i j
    have hbound := @hequal (n ⊕ Fin m) _ _ U V (hgU.trans hgV.symm)
      (fun i => by rw [hgU]; exact hv i) hcomm'
    simp only [U, V, complexColumns_append, complexColumns_zero] at hbound
    exact (gradedNorm_append_compression p (complexColumns u) (complexColumns v)
      (complexColumns w) (fun _ _ => 0) (by simp)).trans hbound

end
end Tridisk.RealGraded
