import Tridisk.FiniteMoments.GridSamplingLaurent
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Nearest roots of unity on the circle -/

namespace Tridisk.FiniteMoments.Grid

/-- An angular displacement of modulus at most π/k reaches the k-th roots of
unity from any unit circle point. -/
theorem nearest_root_angle (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u : ℝ, |u| ≤ Real.pi/(k : ℝ) ∧ (z * angleExp u)^k = 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let h : ℝ := 2*Real.pi/(k : ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  let v : ℝ := Complex.arg z / h
  let j : ℤ := ⌊v+1/2⌋
  let u : ℝ := (j : ℝ)*h - Complex.arg z
  have h₀ := Int.floor_le (v + 1/2)
  have h₁ := Int.lt_floor_add_one (v+1/2)
  change (j : ℝ) ≤ v+1/2 at h₀
  change v+1/2 < (j : ℝ)+1 at h₁
  have hv : v*h = Complex.arg z := div_mul_cancel₀ _ hp.ne'
  have hu : |u| ≤ h/2 := by
    rw [abs_le]
    have hlo : v-1/2 ≤ (j : ℝ) := by linarith
    have hlo' := mul_le_mul_of_nonneg_right hlo hp.le
    have hhi' := mul_le_mul_of_nonneg_right h₀ hp.le
    change -(h/2) ≤ (j : ℝ)*h - Complex.arg z ∧ (j : ℝ)*h - Complex.arg z ≤ h/2
    constructor <;> nlinarith only [hv, hlo', hhi']
  refine ⟨u, ?_, ?_⟩
  · convert hu using 1
    dsimp [h]
    ring
  · have hz' : angleExp (Complex.arg z) = z := by
      simpa [hz, angleExp] using Complex.norm_mul_exp_arg_mul_I z
    rw [← hz', ← angleExp_add, ← angleExp_nat_mul]
    have he : (k : ℝ)*(Complex.arg z + u) = (j : ℝ)*(2*Real.pi) := by
      dsimp [u, h]
      field_simp [hkR.ne']
      <;> ring
    rw [he, angleExp_int_mul]
    have hp' : angleExp (2*Real.pi) = 1 := by
      simpa only [angleExp, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    simp [hp']

end Tridisk.FiniteMoments.Grid
