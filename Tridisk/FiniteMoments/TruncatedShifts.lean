import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Truncated coordinate shifts

A translation of the monomial index set is zero outside the degree ball.
The induced linear translations compose by addition of exponent vectors.
-/

namespace Tridisk.FiniteMoments

open scoped BigOperators

abbrev Exponent (d : ℕ) := Fin d → ℕ

def degree {d : ℕ} (a : Exponent d) : ℕ := ∑ i, a i

@[simp] theorem degree_zero (d : ℕ) : degree (0 : Exponent d) = 0 := by
  simp [degree]

@[simp] theorem degree_add {d : ℕ} (a b : Exponent d) :
    degree (a + b) = degree a + degree b := by
  simp [degree, Finset.sum_add_distrib]

def coordinate {d : ℕ} (i : Fin d) : Exponent d :=
  fun j => if j = i then 1 else 0

@[simp] theorem degree_coordinate {d : ℕ} (i : Fin d) :
    degree (coordinate i) = 1 := by
  simp [degree, coordinate]

def DegreeBall (d N : ℕ) := {a : Exponent d // degree a ≤ N}

private def degreeBallEmbedding (d N : ℕ) : DegreeBall d N ↪ (Fin d → Fin (N + 1)) where
  toFun a i := ⟨a.val i, Nat.lt_succ_of_le <| (Finset.single_le_sum
    (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)).trans a.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

noncomputable instance (d N : ℕ) : Fintype (DegreeBall d N) :=
  Fintype.ofInjective _ (degreeBallEmbedding d N).injective

def advance {d N : ℕ} (a : DegreeBall d N) (b : Exponent d) :
    Option (DegreeBall d N) :=
  if h : degree (a.val + b) ≤ N then some ⟨a.val + b, h⟩ else none

@[simp] theorem advance_zero {d N : ℕ} (a : DegreeBall d N) : advance a 0 = some a := by
  simp [advance, a.property]

theorem advance_comp {d N : ℕ} (a : DegreeBall d N) (b c : Exponent d) :
    (advance a b).bind (fun x => advance x c) = advance a (b + c) := by
  by_cases h : degree a.val + degree b ≤ N
  · simp [advance, h, add_assoc]
  · have hh : ¬ (degree a.val + (degree b + degree c) ≤ N) := by omega
    simp [advance, h, hh]

def shift {d N : ℕ} (i : Fin d) (a : DegreeBall d N) : Option (DegreeBall d N) :=
  advance a (coordinate i)

theorem shifts_commute {d N : ℕ} (i j : Fin d) (a : DegreeBall d N) :
    (shift j a).bind (shift i) = (shift i a).bind (shift j) := by
  simp only [shift, advance_comp, add_comm (coordinate j) (coordinate i)]

def wordExponent {d : ℕ} (w : List (Fin d)) : Exponent d :=
  (w.map coordinate).sum

@[simp] theorem degree_wordExponent {d : ℕ} (w : List (Fin d)) :
    degree (wordExponent w) = w.length := by
  induction w with
  | nil => simp [wordExponent]
  | cons i w ih => simp [wordExponent] at ih ⊢; omega

section Linear

variable (R : Type*) [Semiring R]
variable {d N : ℕ}

/-- The coefficient vectors in the degree-ball monomial basis. -/
abbrev Coefficients (R : Type*) [Semiring R] (d N : ℕ) := DegreeBall d N →₀ R

private noncomputable def translateBasis (b : Exponent d) (a : DegreeBall d N) (r : R) :
    Coefficients R d N :=
  match advance a b with
  | some m => Finsupp.single m r
  | none => 0

/-- Translation on exponents, extended linearly. Terms beyond the cutoff vanish. -/
noncomputable def translate (N : ℕ) (b : Exponent d) :
    Coefficients R d N →ₗ[R] Coefficients R d N :=
  Finsupp.linearCombination R (fun a => translateBasis R b a 1)

theorem translate_single (b : Exponent d) (a : DegreeBall d N) (r : R) :
    translate R N b (Finsupp.single a r) =
      match advance a b with
      | some m => Finsupp.single m r
      | none => 0 := by
  rw [translate, Finsupp.linearCombination_single]
  cases h : advance a b <;> simp [translateBasis, h]

theorem translate_comp (b c : Exponent d) :
    (translate R N b).comp (translate R N c) = translate R N (c + b) := by
  apply Finsupp.lhom_ext
  intro a r
  simp only [LinearMap.comp_apply, translate_single]
  rw [← advance_comp a c b]
  cases h : advance a c <;> simp [translate_single, h]

@[simp] theorem translate_zero :
    translate R N (0 : Exponent d) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a r
  simp [translate_single]

theorem translate_eq_zero (b : Exponent d) (h : N < degree b) :
    translate R N b = 0 := by
  apply Finsupp.lhom_ext
  intro a r
  have hb : ¬ degree a.val + degree b ≤ N := by omega
  simp [translate_single, advance, hb]

/-- The linear map corresponding to truncated multiplication by coordinate i. -/
noncomputable def shiftLinear (N : ℕ) (i : Fin d) :
    Coefficients R d N →ₗ[R] Coefficients R d N :=
  translate R N (coordinate i)

theorem shiftLinear_commute (i j : Fin d) :
    (shiftLinear R N i).comp (shiftLinear R N j) =
      (shiftLinear R N j).comp (shiftLinear R N i) := by
  simp only [shiftLinear, translate_comp, add_comm (coordinate j) (coordinate i)]

noncomputable def shiftProduct (N : ℕ) :
    List (Fin d) → Coefficients R d N →ₗ[R] Coefficients R d N
  | [] => LinearMap.id
  | i :: w => (shiftLinear R N i).comp (shiftProduct N w)

theorem shiftProduct_eq_translate (w : List (Fin d)) :
    shiftProduct R N w = translate R N (wordExponent w) := by
  induction w with
  | nil => simp [shiftProduct, wordExponent]
  | cons i w ih =>
    simp only [shiftProduct, ih, shiftLinear, translate_comp, wordExponent, List.map_cons,
      List.sum_cons, add_comm]

/-- Every word longer than the cutoff acts by the zero map. -/
theorem shiftProduct_eq_zero (w : List (Fin d)) (h : N < w.length) :
    shiftProduct R N w = 0 := by
  rw [shiftProduct_eq_translate]
  exact translate_eq_zero R _ (by simpa using h)

end Linear
end Tridisk.FiniteMoments
