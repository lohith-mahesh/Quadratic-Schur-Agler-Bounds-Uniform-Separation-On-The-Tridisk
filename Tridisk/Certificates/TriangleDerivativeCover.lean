import Tridisk.Certificates.TriangleDerivativeChecks

/-! Proof-producing rectangular covers for the real derivative tests.
The box endpoints and the split order are only certificate data. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

/-- A rectangular test holds at every point in its box. -/
def HasBounds (t : Test) (B : Box 3) : Prop :=
  ∀ x, B.Encloses scale x → JetBounds t (realJet t x)

theorem coverLeaf (t : Test) (B : Box 3) (h : accept t B = true) : HasBounds t B :=
  fun _ hx => accept_sound t h hx

theorem coverSplit (t : Test) (B L R : Box 3) (i : Fin 3) (m : ℤ)
    (hL : Function.update B i ⟨(B i).lower, m⟩ = L)
    (hR : Function.update B i ⟨m, (B i).upper⟩ = R)
    (hl : HasBounds t L) (hr : HasBounds t R) : HasBounds t B := by
  intro x hx
  rcases Interval.encloses_split m (hx i) with h | h
  · apply hl x
    rw [← hL]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simpa [Function.update_of_ne hj] using hx j
  · apply hr x
    rw [← hR]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simpa [Function.update_of_ne hj] using hx j

/-- A literal box used by the certificate. -/
def RectB (a b c : Interval) : Box 3 := ![a,b,c]

theorem splitAxis0 (t : Test) (lo mid hi : ℤ) (b c : Interval)
    (l : HasBounds t (RectB ⟨lo,mid⟩ b c)) (r : HasBounds t (RectB ⟨mid,hi⟩ b c)) :
    HasBounds t (RectB ⟨lo,hi⟩ b c) :=
  coverSplit t _ _ _ 0 mid (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) l r

theorem splitAxis1 (t : Test) (lo mid hi : ℤ) (a c : Interval)
    (l : HasBounds t (RectB a ⟨lo,mid⟩ c)) (r : HasBounds t (RectB a ⟨mid,hi⟩ c)) :
    HasBounds t (RectB a ⟨lo,hi⟩ c) :=
  coverSplit t _ _ _ 1 mid (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) l r

theorem splitAxis2 (t : Test) (lo mid hi : ℤ) (a b : Interval)
    (l : HasBounds t (RectB a b ⟨lo,mid⟩)) (r : HasBounds t (RectB a b ⟨mid,hi⟩)) :
    HasBounds t (RectB a b ⟨lo,hi⟩) :=
  coverSplit t _ _ _ 2 mid (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) l r

end Tridisk.Certificates.TriangleDerivativeChecks
