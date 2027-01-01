import Tridisk.MixedDegree.SymmetricLargePhase
import Tridisk.Certificates.SymmetricLargeNegative
import Tridisk.Certificates.SymmetricLargePositive

/-! The two checked Cayley covers bound the entire large-mean modulus
envelope. -/

namespace Tridisk.SymmetricLarge

theorem large_envelope (C : Fin 4 → ℂ) (S t : ℝ) (hS : 0 ≤ S)
    (ht₀ : 1/7 ≤ t) (ht₁ : t ≤ 1) (hC : coeffBound C S)
    (hT : torusBound C S) (z : ℂ) (hz : ‖z‖=1) :
    ‖C 0+C 1*(t:ℂ)*z+C 2*(t:ℂ)^2*z^2‖ + ‖C 3‖*(1-t^2) ≤ (123/100 : ℝ)*S := by
  have hArc (D : Fin 4 → ℂ) (hc : coeffBound D S) (hv : torusBound D S) (s u : ℝ)
      (hs : s=1 ∨ s = -1) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
      (D 0 + D 1*(t : ℂ) + D 2*(t : ℂ)^2 +
        D 3*((1-t^2 : ℝ) : ℂ)*cayley s u).re ≤ (123/100 : ℝ)*S := by
    have hh : ((1/7 : ℚ) : ℝ) ≤ t := by simpa using ht₀
    rcases hs with rfl|rfl
    · simpa using largePositive D S hS hc hv t u hh
        (by simpa using ht₁) (by simpa using h₀) (by simpa using h₁)
    · simpa using largeNegative D S hS hc hv t u hh
        (by simpa using ht₁) (by simpa using h₀) (by simpa using h₁)
  simpa only [mul_pow,mul_assoc] using phase_reduction C S ((123/100)*S) t hC hT hArc z hz

end Tridisk.SymmetricLarge
