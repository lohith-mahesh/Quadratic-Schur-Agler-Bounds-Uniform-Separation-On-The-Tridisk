import Tridisk.Certificates.IntervalArithmetic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A determinant enclosure from scalar-pivot elimination.
Both signs of nonzero interval pivots are allowed. -/

namespace Tridisk.Certificates

open Matrix
open scoped Matrix

theorem det_succ_schur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ).det := by
  let E : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have h₀ : E (Sum.inl 0) = 0 := rfl
  have h₁ (i : Fin n) : E (Sum.inr i) = i.succ := by
    apply Fin.ext
    change 1 + i.val = i.val + 1
    omega
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => A 0 0
  let I : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (A 0 0)⁻¹
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => A 0 j.succ
  let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => A i.succ 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i.succ j.succ
  have hleft : I * H = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [H,I,Matrix.mul_apply,h,Fin.sum_univ_one]
  letI := invertibleOfLeftInverse H I hleft
  have hmat : A.submatrix E E = fromBlocks H B C D := by
    ext i j
    cases i with
    | inl i =>
      fin_cases i
      cases j with
      | inl j => fin_cases j; simp [Matrix.submatrix,H,h₀]
      | inr j => simp [Matrix.submatrix,B,h₀,h₁]
    | inr i =>
      cases j with
      | inl j => fin_cases j; simp [Matrix.submatrix,C,h₀,h₁]
      | inr j => simp [Matrix.submatrix,D,h₁]
  rw [← Matrix.det_submatrix_equiv_self E A, hmat, det_fromBlocks₁₁,
    invOf_eq_left_inv hleft, det_fin_one]
  have hprod : D - C * I * B = Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ := by
    ext i j
    simp [D,C,I,B,Matrix.mul_apply,Fin.sum_univ_one]
  rw [hprod]
  rfl

def determinantPivotInv (s : ℤ) (a : Interval) : Option Interval :=
  if 0 < a.lower then some (Interval.recip s a)
  else if a.upper < 0 then some ((Interval.recip s a.neg).neg)
  else none

theorem determinantPivotInv_sound {s : ℤ} (hs : 0 < s) {a b : Interval} {x : ℝ}
    (hx : a.Encloses s x) (h : determinantPivotInv s a = some b) :
    x ≠ 0 ∧ b.Encloses s x⁻¹ := by
  unfold determinantPivotInv at h
  split at h
  · next ha =>
    cases h
    have hpos : (0 : ℝ) < a.lower := by exact_mod_cast ha
    refine ⟨?_, Interval.encloses_recip hs ha hx⟩
    intro hx0
    simp [hx0] at hx
    exact (not_le_of_gt hpos) (by simpa only [mul_zero] using hx.1)
  · split at h
    · next ha =>
      cases h
      have hneg : a.upper < 0 := ha
      have hp : 0 < a.neg.lower := by
        change 0 < -a.upper
        omega
      have hc := Interval.encloses_neg (Interval.encloses_recip hs hp (Interval.encloses_neg hx))
      refine ⟨?_, by simpa using hc⟩
      intro hx0
      have hneg' : (a.upper : ℝ) < 0 := by exact_mod_cast hneg
      simp [hx0] at hx
      exact (not_le_of_gt hneg') (by simpa only [mul_zero] using hx.2)
    · simp at h

def determinantSchur (s : ℤ) {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Interval)
    (u : Interval) (i j : Fin n) : Interval :=
  (A i.succ j.succ).sub (Interval.mul s (Interval.mul s (A i.succ 0) u) (A 0 j.succ))

def intervalDeterminant (s : ℤ) : (n : ℕ) →
    (Fin n → Fin n → Interval) → Option Interval
  | 0, _ => some ⟨s,s⟩
  | n+1, A => do
    let a := A 0 0
    let inv ← determinantPivotInv s a
    let D ← intervalDeterminant s n (determinantSchur s A inv)
    return Interval.mul s a D

theorem intervalDeterminant_step {s : ℤ} {n : ℕ} {A : Fin (n+1) → Fin (n+1) → Interval}
    {B : Fin n → Fin n → Interval} {u d : Interval}
    (hu : determinantPivotInv s (A 0 0) = some u)
    (hB : determinantSchur s A u = B)
    (hd : intervalDeterminant s n B = some d) :
    intervalDeterminant s (n+1) A = some (Interval.mul s (A 0 0) d) := by
  simp [intervalDeterminant, hu, hB, hd]

theorem interval_eq_of_projections {a b : Interval} (h : a.lower = b.lower ∧ a.upper = b.upper) :
    a = b := by
  cases a
  cases b
  exact congrArg₂ Interval.mk h.1 h.2

theorem intervalDeterminant_sound {s : ℤ} (hs : 0 < s) {n : ℕ}
    (B : Fin n → Fin n → Interval) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, (B i j).Encloses s (A i j)) {d : Interval}
    (hd : intervalDeterminant s n B = some d) : d.Encloses s A.det := by
  induction n generalizing d with
  | zero =>
    simp only [intervalDeterminant, Option.some.injEq] at hd
    subst d
    simp [Interval.Encloses]
  | succ n ih =>
    cases hi : determinantPivotInv s (B 0 0) with
    | none => simp [intervalDeterminant, hi] at hd
    | some inv =>
      obtain ⟨hnz, hinv⟩ := determinantPivotInv_sound hs (hA 0 0) hi
      let S := determinantSchur s B inv
      cases hr : intervalDeterminant s n S with
      | none =>
        have hn : (do let t ← intervalDeterminant s n S; pure (Interval.mul s (B 0 0) t)) = some d := by
          simpa only [intervalDeterminant, hi, Option.bind_some] using hd
        simp [hr] at hn
      | some r =>
        have he : d = Interval.mul s (B 0 0) r := by
          have hh : (do let t ← intervalDeterminant s n S; pure (Interval.mul s (B 0 0) t)) = some d := by
            simpa only [intervalDeterminant, hi, Option.bind_some] using hd
          simpa [hr] using hh.symm
        subst d
        rw [det_succ_schur A hnz]
        refine Interval.encloses_mul hs (hA 0 0) (ih S _ (fun i j => ?_) hr)
        exact Interval.encloses_sub (hA i.succ j.succ)
          (Interval.encloses_mul hs (Interval.encloses_mul hs (hA i.succ 0) hinv) (hA 0 j.succ))

end Tridisk.Certificates
