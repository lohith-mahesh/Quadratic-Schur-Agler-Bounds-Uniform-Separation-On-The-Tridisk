import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Soundness of a fraction-free positive-pivot step. Completing the
square proves the assertion directly, without identifying the pivots
with leading principal minors. -/

namespace Tridisk.Certificates.PinnedDual

open Finset

def qform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

theorem positive_fractionFree_step {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    {d : ℝ} (hd : 0 < d) (hp : 0 < A 0 0)
    (hs : ∀ i : Fin n, A i.succ 0 = A 0 i.succ)
    (hstep : ∀ i j : Fin n, d*B i j = A 0 0*A i.succ j.succ - A i.succ 0*A 0 j.succ)
    (hB : ∀ x, 0 ≤ qform B x) (x : Fin (n+1) → ℝ) : 0 ≤ qform A x := by
  let p := A 0 0
  let b : Fin n → ℝ := fun i => A 0 i.succ
  let y : Fin n → ℝ := fun i => x i.succ
  let s := ∑ j, b j * y j
  let c := ∑ i, ∑ j, y i * A i.succ j.succ * y j
  have ha : qform A x = p*(x 0)^2 + 2*(x 0)*s + c := by
    unfold qform
    rw [Fin.sum_univ_succ]
    conv_lhs => lhs; rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, sum_add_distrib, hs]
    dsimp [p, s, b, c, y]
    simp only [mul_assoc, ← mul_sum]
    have h (j : Fin n) : x j.succ * (A 0 j.succ * x 0) = x 0 * (A 0 j.succ * x j.succ) := by ring
    simp only [h, ← mul_sum]
    ring
  have hb : d*qform B y = p*c-s^2 := by
    unfold qform
    dsimp [p, s, b, c]
    simp only [mul_sum, sub_mul, sum_mul, sum_sub_distrib, pow_two]
    calc
      _ = ∑ i, ∑ j, y i * (d*B i j) * y j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        simp only [hstep, mul_sub, sub_mul, sum_sub_distrib, hs]
        refine congrArg₂ (·-·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
          (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) <;> ring
  have hz : p*qform A x = (p*x 0+s)^2 + d*qform B y := by
    rw [ha, hb]
    ring
  have hd' := mul_nonneg hd.le (hB y)
  apply nonneg_of_mul_nonneg_right _ hp
  rw [hz]
  exact add_nonneg (sq_nonneg _) hd'

end Tridisk.Certificates.PinnedDual
