import Tridisk.UniformQuotient.EdgePotential

/-! The cut potential also gives the manuscript's marked-path bound. -/

namespace Tridisk.Ray

def followPath (p : Point) : List Coordinate → Point
  | [] => p
  | j :: js => followPath (step j p) js

noncomputable def pathMarks (n : ℕ) (p : Point) : List Coordinate → ℕ
  | [] => 0
  | j :: js => @ite _ (marked (n := n) j p) (Classical.propDecidable _) 1 0 +
      pathMarks n (step j p) js

theorem pathMarks_le_potential (n : ℕ) (p : Point) (js : List Coordinate) :
    potential n p + pathMarks n p js ≤ potential n (followPath p js) := by
  induction js generalizing p with
  | nil => simp [pathMarks, followPath]
  | cons j js ih =>
      simp only [pathMarks, followPath]
      by_cases h : marked (n := n) j p
      · rw [if_pos h, ← add_assoc]
        exact (Nat.add_le_add_right (potential_strict h) _).trans (ih (step j p))
      · rw [if_neg h, zero_add]
        exact (Nat.add_le_add_right (potential_mono (fun i => by simp [step])) _).trans
          (ih (step j p))

theorem pathMarks_le (n : ℕ) (p : Point) (js : List Coordinate) : pathMarks n p js ≤ 6 * n :=
  (Nat.le_add_left _ _).trans ((pathMarks_le_potential n p js).trans (potential_le n _))

end Tridisk.Ray

