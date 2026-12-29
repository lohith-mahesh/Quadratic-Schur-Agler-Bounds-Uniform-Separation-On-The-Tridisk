import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! The reflected digit orders in the nilpotent witness construction. -/

namespace Tridisk.Ray

abbrev Leaf (n : ℕ) := Fin n × Fin n × Fin n

def rankOne {n : ℕ} (s : Leaf n) : ℤ :=
  (s.1.val : ℤ) * n ^ 2 + (s.2.1.val : ℤ) * n + s.2.2.val

def rankTwo {n : ℕ} (s : Leaf n) : ℤ :=
  (s.1.val : ℤ) * n ^ 2 + ((n : ℤ) - 1 - s.2.1.val) * n +
    ((n : ℤ) - 1 - s.2.2.val)

def rankThree {n : ℕ} (s : Leaf n) : ℤ :=
  ((n : ℤ) - 1 - s.1.val) * n ^ 2 + (s.2.1.val : ℤ) * n +
    ((n : ℤ) - 1 - s.2.2.val)

theorem rankOne_add_rankTwo {n : ℕ} (s : Leaf n) :
    rankOne s + rankTwo s = 2 * (s.1.val : ℤ) * n ^ 2 + (n : ℤ) ^ 2 - 1 := by
  unfold rankOne rankTwo
  ring

theorem rankOne_add_rankThree {n : ℕ} (s : Leaf n) :
    rankOne s + rankThree s =
      2 * (s.2.1.val : ℤ) * n + ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + 1) := by
  unfold rankOne rankThree
  ring

theorem rankTwo_add_rankThree {n : ℕ} (s : Leaf n) :
    rankTwo s + rankThree s =
      2 * ((n : ℤ) - 1 - s.2.2.val) + ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + n) := by
  unfold rankTwo rankThree
  ring

private theorem strictMono_of_affine_sum {n k : ℕ} {a b : Fin k → ℤ}
    (ha : StrictMono a) (hb : StrictMono b) {f : Fin k → Fin n}
    {m c : ℤ} (hm : 0 < m) (h : ∀ j, a j + b j = m * (f j).val + c) :
    StrictMono f := by
  intro i j hij
  have hs := add_lt_add (ha hij) (hb hij)
  rw [h i, h j] at hs
  have hs' : m * ((f i).val : ℤ) < m * ((f j).val : ℤ) := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left hs' (le_of_lt hm)

theorem length_le_of_rankOne_rankTwo {n k : ℕ} (s : Fin k → Leaf n)
    (h₁ : StrictMono (rankOne ∘ s)) (h₂ : StrictMono (rankTwo ∘ s)) : k ≤ n := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact Nat.zero_le n
  have hn : 0 < n := (s ⟨0, hk⟩).1.isLt |> Nat.zero_lt_of_lt
  have hm : (0 : ℤ) < 2 * (n : ℤ) ^ 2 := by positivity
  have H := strictMono_of_affine_sum h₁ h₂ (f := fun j => (s j).1) (c := (n : ℤ) ^ 2 - 1) hm (fun j => by
    change rankOne (s j) + rankTwo (s j) = _
    rw [rankOne_add_rankTwo]
    ring)
  simpa using Fintype.card_le_of_injective _ H.injective

theorem length_le_of_rankOne_rankThree {n k : ℕ} (s : Fin k → Leaf n)
    (h₁ : StrictMono (rankOne ∘ s)) (h₃ : StrictMono (rankThree ∘ s)) : k ≤ n := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact Nat.zero_le n
  have hn : 0 < n := (s ⟨0, hk⟩).1.isLt |> Nat.zero_lt_of_lt
  have hm : (0 : ℤ) < 2 * (n : ℤ) := by positivity
  have H := strictMono_of_affine_sum h₁ h₃ (f := fun j => (s j).2.1)
    (c := ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + 1)) hm (fun j => by
    change rankOne (s j) + rankThree (s j) = _
    rw [rankOne_add_rankThree]
    ring)
  simpa using Fintype.card_le_of_injective _ H.injective

theorem length_le_of_rankTwo_rankThree {n k : ℕ} (s : Fin k → Leaf n)
    (h₂ : StrictMono (rankTwo ∘ s)) (h₃ : StrictMono (rankThree ∘ s)) : k ≤ n := by
  let f (j : Fin k) : Fin n := ⟨n - 1 - (s j).2.2.val, by have := (s j).2.2.isLt; omega⟩
  have H := strictMono_of_affine_sum h₂ h₃ (f := f) (by norm_num : (0 : ℤ) < 2)
    (fun j => by
      change rankTwo (s j) + rankThree (s j) =
        2 * (f j).val + ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + n)
      rw [rankTwo_add_rankThree]
      have hj := (s j).2.2.isLt
      dsimp [f]
      push_cast [Nat.cast_sub (by omega : (s j).2.2.val ≤ n - 1),
        Nat.cast_sub (by omega : 1 ≤ n)]
      rfl)
  simpa using Fintype.card_le_of_injective _ H.injective

end Tridisk.Ray
