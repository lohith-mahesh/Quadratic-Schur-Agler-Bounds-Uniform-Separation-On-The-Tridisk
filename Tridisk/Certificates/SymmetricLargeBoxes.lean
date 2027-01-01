import Tridisk.Certificates.SymmetricLargeInterpolation

/-! Composing adjacent rational rectangle certificates. -/

namespace Tridisk.SymmetricLarge

def CoverBound (s a b c d : ℚ) : Prop :=
  ∀ (C : Fin 4 → ℂ) (S : ℝ), 0 ≤ S → coeffBound C S → torusBound C S →
  ∀ t u : ℝ, (a:ℝ) ≤ t → t ≤ (b:ℝ) → (c:ℝ) ≤ u → u ≤ (d:ℝ) →
    (C 0+C 1*(t : ℂ)+C 2*(t : ℂ)^2+C 3*((1-t^2 : ℝ) : ℂ)*cayley (s : ℝ) u).re ≤
      (123/100 : ℝ)*S

theorem combine_t {s a b c d m : ℚ}
    (hL : CoverBound s a m c d)
    (hR : CoverBound s m b c d) : CoverBound s a b c d := by
  intro C S hS hC hT t u ha hb hc hd
  by_cases h : t ≤ (m : ℝ)
  · exact hL C S hS hC hT t u ha h hc hd
  · exact hR C S hS hC hT t u (le_of_not_ge h) hb hc hd

theorem combine_u {s a b c d m : ℚ}
    (hL : CoverBound s a b c m)
    (hR : CoverBound s a b m d) : CoverBound s a b c d := by
  intro C S hS hC hT t u ha hb hc hd
  by_cases h : u ≤ (m : ℝ)
  · exact hL C S hS hC hT t u ha hb hc h
  · exact hR C S hS hC hT t u ha hb (le_of_not_ge h) hd

theorem of_controls {s a b c d : ℚ} (W : Fin 3 → Fin 3 → List WeightedAtom)
    (hab : a < b) (hcd : c < d) (hc : 0 ≤ c)
    (h : ∀ i j, check (123/100) (controlForm s (linControl a b i) (sqControl a b i)
      (linControl c d j) (sqControl c d j)) (W i j) = true) :
    CoverBound s a b c d := by
  intro C S hS hC hT t u ha hb hu₀ hu₁
  apply rectangle_sound C _ s a b c d hab hcd hc _ t u ha hb hu₀ hu₁
  intro i j
  simpa using pairing_le_of_check C S hS hC hT _ _ _ (h i j)

end Tridisk.SymmetricLarge
