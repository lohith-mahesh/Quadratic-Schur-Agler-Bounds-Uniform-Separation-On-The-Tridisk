import Tridisk.Certificates.IntervalArithmetic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Entrywise sound fixed-scale matrix operations for the Schur certificates. -/

namespace Tridisk.FreeCoordinate.SchurIntervalMatrices

open Tridisk.Certificates
open scoped BigOperators Matrix

abbrev Box (m n : Type*) := Matrix m n Interval

def Encloses {m n : Type*} (s : ℤ) (a : Box m n) (x : Matrix m n ℝ) : Prop :=
  ∀ i j, (a i j).Encloses s (x i j)

def rational {m n : Type*} (s : ℤ) (a : Matrix m n ℤ) (d : ℤ) : Box m n :=
  fun i j => Interval.encloseRational s (a i j) d

theorem encloses_rational {m n : Type*} (s : ℤ) (a : Matrix m n ℤ) {d : ℤ} (hd : 0 < d) :
    Encloses s (rational s a d) (fun i j => (a i j : ℝ) / d) :=
  fun i j => Interval.encloses_rational s (a i j) d hd

def add {m n : Type*} (a b : Box m n) : Box m n :=
  fun i j => (a i j).add (b i j)

def sub {m n : Type*} (a b : Box m n) : Box m n :=
  fun i j => (a i j).sub (b i j)

theorem encloses_add {m n : Type*} {s : ℤ} {a b : Box m n} {x y : Matrix m n ℝ}
    (ha : Encloses s a x) (hb : Encloses s b y) : Encloses s (add a b) (x + y) :=
  fun i j => Interval.encloses_add (ha i j) (hb i j)

theorem encloses_sub {m n : Type*} {s : ℤ} {a b : Box m n} {x y : Matrix m n ℝ}
    (ha : Encloses s a x) (hb : Encloses s b y) : Encloses s (sub a b) (x - y) :=
  fun i j => Interval.encloses_sub (ha i j) (hb i j)

theorem encloses_transpose {m n : Type*} {s : ℤ} {a : Box m n} {x : Matrix m n ℝ}
    (ha : Encloses s a x) : Encloses s aᵀ xᵀ :=
  fun i j => ha j i

theorem encloses_submatrix {m n m' n' : Type*} {s : ℤ} {a : Box m n}
    {x : Matrix m n ℝ} (ha : Encloses s a x) (f : m' → m) (g : n' → n) :
    Encloses s (a.submatrix f g) (x.submatrix f g) :=
  fun i j => ha (f i) (g j)

def sum : (n : ℕ) → (Fin n → Interval) → Interval
  | 0, _ => ⟨0, 0⟩
  | n+1, a => (a 0).add (sum n (fun i => a i.succ))

theorem encloses_sum {n : ℕ} {s : ℤ} {a : Fin n → Interval} {x : Fin n → ℝ}
    (ha : ∀ i, (a i).Encloses s (x i)) :
    (sum n a).Encloses s (∑ i, x i) := by
  induction n with
  | zero => simp [sum, Interval.Encloses]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact Interval.encloses_add (ha 0) (ih (fun i => ha i.succ))

def dot {n : ℕ} (s : ℤ) (a b : Fin n → Interval) : Interval :=
  sum n (fun i => Interval.mul s (a i) (b i))

theorem encloses_dot {n : ℕ} {s : ℤ} (hs : 0 < s) {a b : Fin n → Interval}
    {x y : Fin n → ℝ} (ha : ∀ i, (a i).Encloses s (x i)) (hb : ∀ i, (b i).Encloses s (y i)) :
    (dot s a b).Encloses s (∑ i, x i * y i) :=
  encloses_sum (fun i => Interval.encloses_mul hs (ha i) (hb i))

def mul {m n : Type*} {k : ℕ} (s : ℤ) (a : Box m (Fin k)) (b : Box (Fin k) n) :
    Box m n :=
  fun i j => dot s (a i) (fun h => b h j)

theorem encloses_mul {m n : Type*} {k : ℕ} {s : ℤ} (hs : 0 < s)
    {a : Box m (Fin k)} {b : Box (Fin k) n} {x : Matrix m (Fin k) ℝ}
    {y : Matrix (Fin k) n ℝ} (ha : Encloses s a x) (hb : Encloses s b y) :
    Encloses s (mul s a b) (x * y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact encloses_dot hs (ha i) (fun h => hb h j)

theorem encloses_sandwich {m n : ℕ} {s : ℤ} (hs : 0 < s)
    {a : Box (Fin m) (Fin n)} {b : Box (Fin n) (Fin n)}
    {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin n) (Fin n) ℝ}
    (ha : Encloses s a x) (hb : Encloses s b y) :
    Encloses s (mul s (mul s a b) aᵀ) (x * y * xᵀ) :=
  encloses_mul hs (encloses_mul hs ha hb) (encloses_transpose ha)


/-- A reciprocal on either component of the complement of zero.
Its soundness requires a strict endpoint separation from zero. -/
def signedRecip (s : ℤ) (a : Interval) : Interval :=
  if a.upper < 0 then (Interval.recip s a.neg).neg else Interval.recip s a

theorem encloses_signedRecip {s : ℤ} {a : Interval} {x : ℝ}
    (hs : 0 < s) (ha : 0 < a.lower ∨ a.upper < 0) (hx : a.Encloses s x) :
    (signedRecip s a).Encloses s x⁻¹ := by
  by_cases h : a.upper < 0
  · rw [signedRecip, if_pos h]
    have hh : 0 < a.neg.lower := neg_pos.mpr h
    simpa only [inv_neg, neg_neg] using
      Interval.encloses_neg (Interval.encloses_recip hs hh (Interval.encloses_neg hx))
  · rw [signedRecip, if_neg h]
    exact Interval.encloses_recip hs (ha.resolve_right h) hx

theorem ne_zero_of_separated {s : ℤ} {a : Interval} {x : ℝ}
    (ha : 0 < a.lower ∨ a.upper < 0) (hx : a.Encloses s x) : x ≠ 0 := by
  intro hz
  subst x
  have hl : (a.lower : ℝ) ≤ 0 := by simpa using hx.1
  have hu : (0 : ℝ) ≤ a.upper := by simpa using hx.2
  exact ha.elim (not_lt_of_ge (by exact_mod_cast hl)) (not_lt_of_ge (by exact_mod_cast hu))

private def adjugateEntries {α : Type*}
    (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) : Matrix (Fin 3) (Fin 3) α :=
  ![![D 1 2 1 2, D 0 2 2 1, D 0 1 1 2],
    ![D 1 2 2 0, D 0 2 0 2, D 0 1 2 0],
    ![D 1 2 0 1, D 0 2 1 0, D 0 1 0 1]]

def adjugateBox3 (s : ℤ) (a : Box (Fin 3) (Fin 3)) : Box (Fin 3) (Fin 3) :=
  adjugateEntries (fun i j k l =>
    (Interval.mul s (a i k) (a j l)).sub (Interval.mul s (a i l) (a j k)))

noncomputable def adjugate3 (x : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  adjugateEntries (fun i j k l => x i k * x j l - x i l * x j k)

theorem encloses_adjugateBox3 {s : ℤ} (hs : 0 < s) {a : Box (Fin 3) (Fin 3)}
    {x : Matrix (Fin 3) (Fin 3) ℝ} (ha : Encloses s a x) :
    Encloses s (adjugateBox3 s a) (adjugate3 x) := by
  have hd (i j k l : Fin 3) :
      ((Interval.mul s (a i k) (a j l)).sub (Interval.mul s (a i l) (a j k))).Encloses s
        (x i k * x j l - x i l * x j k) :=
    Interval.encloses_sub (Interval.encloses_mul hs (ha i k) (ha j l))
      (Interval.encloses_mul hs (ha i l) (ha j k))
  intro i j
  fin_cases i <;> fin_cases j <;> exact hd _ _ _ _

def determinantBox3 (s : ℤ) (a : Box (Fin 3) (Fin 3)) : Interval :=
  dot s (a 0) (fun i => adjugateBox3 s a i 0)

theorem encloses_determinantBox3 {s : ℤ} (hs : 0 < s) {a : Box (Fin 3) (Fin 3)}
    {x : Matrix (Fin 3) (Fin 3) ℝ} (ha : Encloses s a x) :
    (determinantBox3 s a).Encloses s x.det := by
  have h := encloses_dot hs (ha 0) (fun i => encloses_adjugateBox3 hs ha i 0)
  have he : (∑ i, x 0 i * adjugate3 x i 0) = x.det := by
    rw [Matrix.det_fin_three, Fin.sum_univ_three]
    simp [adjugate3, adjugateEntries]
    ring
  rw [he] at h
  exact h

def inverseBox3 (s : ℤ) (a : Box (Fin 3) (Fin 3)) : Box (Fin 3) (Fin 3) :=
  fun i j => Interval.mul s (signedRecip s (determinantBox3 s a)) (adjugateBox3 s a i j)

/-- Direct cofactor formula, avoiding division by any individual pivot. -/
noncomputable def inverse3 (x : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (x.det)⁻¹ • adjugate3 x

theorem encloses_inverseBox3 {s : ℤ} (hs : 0 < s) {a : Box (Fin 3) (Fin 3)}
    {x : Matrix (Fin 3) (Fin 3) ℝ} (ha : Encloses s a x)
    (hd : 0 < (determinantBox3 s a).lower ∨ (determinantBox3 s a).upper < 0) :
    Encloses s (inverseBox3 s a) (inverse3 x) :=
  fun i j => Interval.encloses_mul hs
    (encloses_signedRecip hs hd (encloses_determinantBox3 hs ha))
    (encloses_adjugateBox3 hs ha i j)

private theorem adjugate_mul3 (x : Matrix (Fin 3) (Fin 3) ℝ) :
    adjugate3 x * x = x.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.one_apply,
      adjugate3, adjugateEntries] <;> ring

private theorem mul_adjugate3 (x : Matrix (Fin 3) (Fin 3) ℝ) :
    x * adjugate3 x = x.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.one_apply,
      adjugate3, adjugateEntries] <;> ring

theorem inverse3_mul (x : Matrix (Fin 3) (Fin 3) ℝ) (hd : x.det ≠ 0) :
    inverse3 x * x = 1 := by
  rw [inverse3, Matrix.smul_mul, adjugate_mul3, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem mul_inverse3 (x : Matrix (Fin 3) (Fin 3) ℝ) (hd : x.det ≠ 0) :
    x * inverse3 x = 1 := by
  rw [inverse3, Matrix.mul_smul, mul_adjugate3, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem determinant_ne_zero {s : ℤ} (hs : 0 < s) {a : Box (Fin 3) (Fin 3)}
    {x : Matrix (Fin 3) (Fin 3) ℝ} (ha : Encloses s a x)
    (hd : 0 < (determinantBox3 s a).lower ∨ (determinantBox3 s a).upper < 0) :
    x.det ≠ 0 :=
  ne_zero_of_separated hd (encloses_determinantBox3 hs ha)


theorem inverse3_eq_nonsingInv (x : Matrix (Fin 3) (Fin 3) ℝ) (hd : x.det ≠ 0) :
    inverse3 x = x⁻¹ := by
  have h : x * x⁻¹ = 1 := Matrix.mul_nonsing_inv x (isUnit_iff_ne_zero.mpr hd)
  calc
    inverse3 x = inverse3 x * (x * x⁻¹) := by rw [h, mul_one]
    _ = x⁻¹ := by rw [← Matrix.mul_assoc, inverse3_mul x hd, one_mul]

theorem encloses_nonsingInv3 {s : ℤ} (hs : 0 < s) {a : Box (Fin 3) (Fin 3)}
    {x : Matrix (Fin 3) (Fin 3) ℝ} (ha : Encloses s a x)
    (hd : 0 < (determinantBox3 s a).lower ∨ (determinantBox3 s a).upper < 0) :
    Encloses s (inverseBox3 s a) x⁻¹ := by
  rw [← inverse3_eq_nonsingInv x (determinant_ne_zero hs ha hd)]
  exact encloses_inverseBox3 hs ha hd

end Tridisk.FreeCoordinate.SchurIntervalMatrices
