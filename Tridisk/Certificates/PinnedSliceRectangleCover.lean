import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A rectangle-cover tree can tighten its upper gain edge before splitting.
Empty leaves must be certified; a numerical replay cannot simply omit them. -/

namespace Tridisk.Certificates

structure PinnedSliceRectangle where
  aLo : ℚ
  aHi : ℚ
  mLo : ℚ
  mHi : ℚ

namespace PinnedSliceRectangle

def Contains (R : PinnedSliceRectangle) (a m : ℝ) : Prop :=
  (R.aLo : ℝ) ≤ a ∧ a ≤ (R.aHi : ℝ) ∧ (R.mLo : ℝ) ≤ m ∧ m ≤ (R.mHi : ℝ)

def clip (R : PinnedSliceRectangle) (cap : ℚ) : PinnedSliceRectangle :=
  {R with mHi := min R.mHi cap}

theorem contains_clip {R : PinnedSliceRectangle} {cap : ℚ} {a m : ℝ}
    (h : R.Contains a m) (hcap : m ≤ (cap : ℝ)) : (R.clip cap).Contains a m := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  refine ⟨h₀,h₁,h₂,?_⟩
  change m ≤ ((min R.mHi cap : ℚ) : ℝ)
  rw [Rat.cast_min]
  exact le_min h₃ hcap

end PinnedSliceRectangle

/-- Nodes record the upper gain ceiling before any split. A checked leaf
may be empty or supply an index to a separate exact polygon witness. -/
inductive PinnedSliceRectangleTree where
  | empty (cap : ℚ)
  | leaf (cap : ℚ) (witness : ℕ)
  | splitA (cap cut : ℚ) (left right : PinnedSliceRectangleTree)
  | splitM (cap cut : ℚ) (left right : PinnedSliceRectangleTree)

namespace PinnedSliceRectangleTree

/-- An executable traversal. The caller supplies the radial ceiling and
polygon leaf checks; the tree verifies how their domains fit together. -/
def check (g : ℚ) (checkCap : ℚ → ℚ → Bool)
    (checkLeaf : PinnedSliceRectangle → ℕ → Bool) :
    PinnedSliceRectangleTree → PinnedSliceRectangle → Bool
  | .empty cap, R =>
      checkCap R.aLo cap &&
        decide ((R.clip cap).mHi < R.mLo ∨ (R.clip cap).mHi ≤ g)
  | .leaf cap i, R =>
      checkCap R.aLo cap && checkLeaf (R.clip cap) i
  | .splitA cap cut left right, R =>
      checkCap R.aLo cap &&
        check g checkCap checkLeaf left {R.clip cap with aHi := cut} &&
        check g checkCap checkLeaf right {R.clip cap with aLo := cut}
  | .splitM cap cut left right, R =>
      checkCap R.aLo cap &&
        check g checkCap checkLeaf left {R.clip cap with mHi := cut} &&
        check g checkCap checkLeaf right {R.clip cap with mLo := cut}

/-- If the radial ceiling and polygon witness checks are sound, a successful
tree certificate proves the result on the whole parent rectangle above the
gain cutoff. -/
theorem check_sound (g : ℚ) (checkCap : ℚ → ℚ → Bool)
    (checkLeaf : PinnedSliceRectangle → ℕ → Bool)
    (admissible good : ℝ → ℝ → Prop)
    (capSound : ∀ a₀ cap : ℚ, checkCap a₀ cap = true →
      ∀ a m : ℝ, (a₀ : ℝ) ≤ a → admissible a m → m ≤ (cap : ℝ))
    (leafSound : ∀ R i, checkLeaf R i = true →
      ∀ a m : ℝ, R.Contains a m → (g : ℝ) < m → admissible a m → good a m)
    (tree : PinnedSliceRectangleTree) (R : PinnedSliceRectangle)
    (h : check g checkCap checkLeaf tree R = true)
    (a m : ℝ) (hR : R.Contains a m) (hg : (g : ℝ) < m)
    (ha : admissible a m) : good a m := by
  induction tree generalizing R with
  | empty cap =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := PinnedSliceRectangle.contains_clip hR (capSound _ _ h.1 a m hR.1 ha)
    obtain ⟨_,_,hlo,hhi⟩ := hh
    rcases h.2 with hlt|hle
    · exact ((not_le_of_gt (show (((R.clip cap).mHi : ℚ) : ℝ) < (R.mLo : ℝ) by exact_mod_cast hlt))
        (hlo.trans hhi)).elim
    · exact ((not_le_of_gt hg) (hhi.trans (by exact_mod_cast hle))).elim
  | leaf cap i =>
    simp only [check,Bool.and_eq_true] at h
    exact leafSound _ _ h.2 a m (PinnedSliceRectangle.contains_clip hR (capSound _ _ h.1 a m hR.1 ha)) hg ha
  | splitA cap cut left right ihl ihr =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨⟨hc,hl⟩,hr⟩ := h
    obtain ⟨h₀,h₁,h₂,h₃⟩ := PinnedSliceRectangle.contains_clip hR (capSound _ _ hc a m hR.1 ha)
    by_cases haa : a ≤ (cut : ℝ)
    · exact ihl _ hl ⟨h₀,haa,h₂,h₃⟩
    · exact ihr _ hr ⟨(lt_of_not_ge haa).le,h₁,h₂,h₃⟩
  | splitM cap cut left right ihl ihr =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨⟨hc,hl⟩,hr⟩ := h
    obtain ⟨h₀,h₁,h₂,h₃⟩ := PinnedSliceRectangle.contains_clip hR (capSound _ _ hc a m hR.1 ha)
    by_cases hmm : m ≤ (cut : ℝ)
    · exact ihl _ hl ⟨h₀,h₁,h₂,hmm⟩
    · exact ihr _ hr ⟨h₀,h₁,(lt_of_not_ge hmm).le,h₃⟩

end PinnedSliceRectangleTree
end Tridisk.Certificates
