import Tridisk.Foundations.Norms
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Coefficientwise matrix polynomial evaluation on a three-grade triple. -/

namespace Tridisk.RealGraded

open scoped Matrix BigOperators
open Matrix
noncomputable section

abbrev Grade (n : Type*) := Unit ⊕ (n ⊕ Unit)

abbrev bottom {n : Type*} : Grade n := .inl ()
abbrev middle {n : Type*} (i : n) : Grade n := .inr (.inl i)
abbrev top {n : Type*} : Grade n := .inr (.inr ())

def grade {n : Type*} : Grade n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

@[simp] theorem grade_bottom {n : Type*} : grade (bottom : Grade n) = 0 := rfl
@[simp] theorem grade_middle {n : Type*} (j : n) : grade (middle j) = 1 := rfl
@[simp] theorem grade_top {n : Type*} : grade (top : Grade n) = 2 := rfl

theorem grade_le_two {n : Type*} (g : Grade n) : grade g ≤ 2 := by
  rcases g with a | (a | a) <;> simp [grade]

variable {n a : Type*} [Fintype n]

/-- The outgoing row is supplied as coefficients, without conjugation. -/
def gradedBlock (u v : Fin 3 → n → ℂ) (i : Fin 3) : Matrix (Grade n) (Grade n) ℂ
  | .inr (.inl j), .inl _ => u i j
  | .inr (.inr _), .inr (.inl j) => v i j
  | _, _ => 0

def cornerBlock (s : ℂ) : Matrix (Grade n) (Grade n) ℂ
  | .inr (.inr _), .inl _ => s
  | _, _ => 0

@[simp] theorem gradedBlock_mul (u v : Fin 3 → n → ℂ) (i j : Fin 3) :
    gradedBlock u v i * gradedBlock u v j = cornerBlock (∑ t, v i t * u j t) := by
  ext b c
  rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, gradedBlock, cornerBlock]

@[simp] theorem gradedBlock_mul_corner (u v : Fin 3 → n → ℂ) (i : Fin 3) (s : ℂ) :
    gradedBlock u v i * cornerBlock s = 0 := by
  ext b c
  rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, gradedBlock, cornerBlock]

@[simp] theorem corner_mul_gradedBlock (u v : Fin 3 → n → ℂ) (i : Fin 3) (s : ℂ) :
    cornerBlock s * gradedBlock u v i = 0 := by
  ext b c
  rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, gradedBlock, cornerBlock]

theorem gradedBlock_commute (u v : Fin 3 → n → ℂ)
    (h : ∀ i j, (∑ t, v i t * u j t) = ∑ t, v j t * u i t) (i j : Fin 3) :
    Commute (gradedBlock u v i) (gradedBlock u v j) := by
  change _ * _ = _ * _
  simp [h i j]

/-- The variables in a monomial, in coordinate order. -/
def monomialLetters (d : Fin 3 →₀ ℕ) : List (Fin 3) :=
  (List.ofFn fun i : Fin 3 => List.replicate (d i) i).flatten

variable [DecidableEq n]
def wordBlock (u v : Fin 3 → n → ℂ) (l : List (Fin 3)) : Matrix (Grade n) (Grade n) ℂ :=
  (l.map (gradedBlock u v)).prod

theorem wordBlock_long (u v : Fin 3 → n → ℂ) (l : List (Fin 3)) (hl : 3 ≤ l.length) :
    wordBlock u v l = 0 := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp only [wordBlock, List.map_cons, List.prod_cons, ← mul_assoc,
      gradedBlock_mul, gradedBlock_mul_corner, corner_mul_gradedBlock, zero_mul]

theorem wordBlock_support (u v : Fin 3 → n → ℂ) (l : List (Fin 3)) (b c : Grade n)
    (h : grade b ≠ grade c + l.length) : wordBlock u v l b c = 0 := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · have hne : b ≠ c := fun e => h (by simp [e])
    simp [wordBlock, Matrix.one_apply_ne hne]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
      simp_all [grade, gradedBlock]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      gradedBlock_mul]
    rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
      simp_all [grade, cornerBlock]
  · rw [wordBlock_long u v _ (by simp)]
    rfl

def gradedEval (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ) :
    Matrix (a × Grade n) (a × Grade n) ℂ :=
  fun b c => (p b.1 c.1).sum fun d co => co * wordBlock u v (monomialLetters d) b.2 c.2

def scalarEval (p : a → a → Polynomial 3) (z : Fin 3 → ℂ) : Matrix a a ℂ :=
  fun b c => MvPolynomial.eval z (p b c)

def wordValue (z : Fin 3 → ℂ) (l : List (Fin 3)) : ℂ := (l.map z).prod

theorem scalarEval_eq_sum (p : a → a → Polynomial 3) (z : Fin 3 → ℂ) (b c : a) :
    scalarEval p z b c = (p b c).sum fun d co => co * wordValue z (monomialLetters d) := by
  classical
  rw [scalarEval, MvPolynomial.eval_eq', MvPolynomial.sum_def]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  simp [wordValue, monomialLetters, Fin.prod_univ_succ]

theorem wordValue_phase (z : Fin 3 → ℂ) (w : ℂ) (l : List (Fin 3)) :
    wordValue (fun i => w * z i) l = w ^ l.length * wordValue z l := by
  induction l with
  | nil => simp [wordValue]
  | cons i l ih => simp only [wordValue, List.map_cons, List.prod_cons, List.length_cons] at *
                   rw [ih, pow_succ]
                   ring

end

end Tridisk.RealGraded
