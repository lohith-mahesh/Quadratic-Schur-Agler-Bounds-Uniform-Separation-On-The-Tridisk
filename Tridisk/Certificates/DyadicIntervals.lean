import Lean.Elab.Tactic.Omega

/-! Integer endpoints at a common scale. Membership compares an exact
rational argument against both endpoint products, without rounding. -/

namespace Tridisk.Certificates

structure Interval where
  lower : Int
  upper : Int

namespace Interval

/-- The rational number numerator / denominator lies in the interval whose
endpoints are lower / scale and upper / scale. The caller uses positive
scale and denominator. -/
def Contains (a : Interval) (scale numerator denominator : Int) : Prop :=
  a.lower * denominator ≤ numerator * scale ∧
  numerator * scale ≤ a.upper * denominator

def add (a b : Interval) : Interval := ⟨a.lower + b.lower, a.upper + b.upper⟩

def neg (a : Interval) : Interval := ⟨-a.upper, -a.lower⟩

def sub (a b : Interval) : Interval := a.add b.neg

theorem contains_add {a b : Interval} {scale x y d : Int}
    (hx : a.Contains scale x d) (hy : b.Contains scale y d) :
    (a.add b).Contains scale (x + y) d := by
  rcases hx with ⟨hxl, hxu⟩
  rcases hy with ⟨hyl, hyu⟩
  simp only [Contains, add, Int.add_mul]
  omega

theorem contains_neg {a : Interval} {scale x d : Int} (hx : a.Contains scale x d) :
    a.neg.Contains scale (-x) d := by
  rcases hx with ⟨hl, hu⟩
  simp only [Contains, neg, Int.neg_mul]
  omega

theorem contains_sub {a b : Interval} {scale x y d : Int}
    (hx : a.Contains scale x d) (hy : b.Contains scale y d) :
    (a.sub b).Contains scale (x - y) d := by
  simpa only [sub, Int.sub_eq_add_neg] using contains_add hx (contains_neg hy)

/-- Splitting at an integer midpoint does not remove any rational value.
This is the one-coordinate coverage step for recursively checked boxes. -/
theorem contains_split {a : Interval} {scale x d : Int} (m : Int)
    (hx : a.Contains scale x d) :
    (Interval.mk a.lower m).Contains scale x d ∨
      (Interval.mk m a.upper).Contains scale x d := by
  rcases hx with ⟨hl, hu⟩
  by_cases h : x * scale ≤ m * d
  · exact Or.inl ⟨hl, h⟩
  · exact Or.inr ⟨by change m * d ≤ x * scale; omega, hu⟩

/-- A subdivided interval, with leaves determined by the integer cut points. -/
inductive SplitTree where
  | leaf : SplitTree
  | branch (cut : Int) (left right : SplitTree) : SplitTree

def SplitTree.leaves : SplitTree → Interval → List Interval
  | .leaf, a => [a]
  | .branch m l r, a => l.leaves ⟨a.lower, m⟩ ++ r.leaves ⟨m, a.upper⟩

theorem SplitTree.covered (tree : SplitTree) {a : Interval} {scale x d : Int}
    (hx : a.Contains scale x d) :
    ∃ b ∈ tree.leaves a, b.Contains scale x d := by
  induction tree generalizing a with
  | leaf => exact ⟨a, by simp [leaves], hx⟩
  | branch m _ _ ihl ihr =>
    rcases a.contains_split m hx with hl | hr
    · obtain ⟨b, hb, h⟩ := ihl hl
      exact ⟨b, by simp [leaves, hb], h⟩
    · obtain ⟨b, hb, h⟩ := ihr hr
      exact ⟨b, by simp [leaves, hb], h⟩

end Interval
end Tridisk.Certificates
