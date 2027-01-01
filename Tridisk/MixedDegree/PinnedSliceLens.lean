import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Real lens inequalities for the signed sums of affine slice coefficients. -/

namespace Tridisk.MixedDegree

private theorem pinnedSliceLens_sq_of_probe (L P Q x y c s : ℝ)
    (hL : 1/2 < L) (hxy : x^2+y^2 ≤ 1) (hcs : c^2+s^2 = 1)
    (h : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → t*(y*c+x*s)-L*t^2 ≤ P*c^2+Q*s^2) :
    (y*c+x*s)^2 ≤ 4*L*(P*c^2+Q*s^2) := by
  have hprod : (x^2+y^2)*(c^2+s^2) ≤ 1 := by rwa [hcs,mul_one]
  have hsq : (y*c+x*s)^2 ≤ 1 := by
    nlinarith only [hprod,sq_nonneg (x*c-y*s)]
  have hz : |y*c+x*s| ≤ 1 :=
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by simpa only [sq_abs, one_pow] using hsq)
  have hden : 0 < 2*L := by linarith
  have ht₀ : -1 ≤ (y*c+x*s)/(2*L) := by
    apply (le_div_iff₀ hden).2
    have := (abs_le.mp hz).1
    linarith
  have ht₁ : (y*c+x*s)/(2*L) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    have := (abs_le.mp hz).2
    linarith
  have hmax := h _ ht₀ ht₁
  have he : ((y*c+x*s)/(2*L))*(y*c+x*s)-L*((y*c+x*s)/(2*L))^2 =
      (y*c+x*s)^2/(4*L) := by
    field_simp [show L ≠ 0 by linarith]
    <;> ring
  rw [he] at hmax
  have := (div_le_iff₀ (show 0 < 4*L by linarith)).1 hmax
  nlinarith only [this]

/-- The signed-probe inequality, valid for every direction on the unit circle,
places the signed sum in the corresponding lens. This denominator-free form
also permits the degenerate limit to be treated separately. -/
theorem pinnedSliceLens_of_signed_probe (U Δ x y : ℝ)
    (hU : 0 < U) (hΔ : 0 < Δ) (hU' : U < 11 / 25)
    (hxy : x^2+y^2 ≤ 1)
    (h : ∀ c s : ℝ, c^2+s^2 = 1 → ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      t*(y*c+x*s)-(2-U-|x|)*t^2 ≤ Δ*c^2+U*s^2) :
    (|x| + 2*U)^2/(8*U)+y^2/(8*Δ) ≤ 1 := by
  have hx : |x| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    (by rw [sq_abs,one_pow]; linarith only [hxy,sq_nonneg y])
  let L := 2-U-|x|
  have hL : 1/2 < L := by dsimp [L]; linarith
  have hdir (c s : ℝ) : (y*c+x*s)^2 ≤ 4*L*(Δ*c^2+U*s^2) := by
    by_cases hz : c^2+s^2 = 0
    · have hc : c=0 := by nlinarith only [hz,sq_nonneg s]
      have hs : s=0 := by nlinarith only [hz,sq_nonneg c]
      simp [hc,hs]
    · let ρ := Real.sqrt (c^2+s^2)
      have hr2 : ρ^2 = c^2+s^2 := Real.sq_sqrt (by positivity)
      have hr : 0 < ρ := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))
      have hcs : (c/ρ)^2+(s/ρ)^2 = 1 := by
        field_simp [hr.ne']
        nlinarith only [hr2]
      have hh := pinnedSliceLens_sq_of_probe L Δ U x y (c/ρ) (s/ρ) hL hxy hcs (h _ _ hcs)
      have hcleared : (y*c+x*s)^2 / ρ^2 ≤ 4*L*(Δ*c^2+U*s^2) / ρ^2 := by
        convert hh using 1 <;> field_simp [hr.ne'] <;> ring
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < ρ^2)).1 hcleared
  let N := U*y^2+Δ*x^2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have ho : N ≤ 4*L*Δ*U := by
    by_cases hzero : N = 0
    · rw [hzero]
      positivity
    · have hpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hzero)
      apply le_of_mul_le_mul_right _ hpos
      have hh := hdir (U*y) (Δ*x)
      dsimp [N]
      dsimp [L] at hh ⊢
      nlinarith only [hh]
  have hneU : U ≠ 0 := hU.ne'
  have hneΔ : Δ ≠ 0 := hΔ.ne'
  apply le_of_mul_le_mul_right _ (show 0 < 8*U*Δ by positivity)
  have he : ((|x|+2*U)^2/(8*U)+y^2/(8*Δ)) * (8*U*Δ) =
      (|x|+2*U)^2 * Δ + y^2*U := by
    field_simp [hneU,hneΔ]
    <;> ring
  rw [he,one_mul]
  dsimp [N,L] at ho
  nlinarith only [ho, congrArg (fun z : ℝ => z * Δ) (sq_abs x)]

end Tridisk.MixedDegree
