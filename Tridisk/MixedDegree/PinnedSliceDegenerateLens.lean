import Tridisk.MixedDegree.PinnedSliceLens

/-! The signed-probe lens when its vertical scale vanishes. -/

namespace Tridisk.MixedDegree

/-- A zero deficit forces zero imaginary part, with the same horizontal
bound in denominator-free form. In particular, if (U=0), the signed sum
is zero. -/
theorem pinnedSliceDegenerateLens_of_signed_probe (U x y : ℝ)
    (hU : 0 ≤ U) (hU' : U < 11/25) (hxy : x^2+y^2 ≤ 1)
    (h : ∀ c s : ℝ, c^2+s^2=1 → ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      t*(y*c+x*s)-(2-U-|x|)*t^2 ≤ U*s^2) :
    y=0 ∧ (|x|+2*U)^2 ≤ 8*U := by
  have hx : |x| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    (by rw [sq_abs,one_pow]; linarith only [hxy,sq_nonneg y])
  have hy : |y| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    (by rw [sq_abs,one_pow]; linarith only [hxy,sq_nonneg x])
  let L := 2-U-|x|
  have hL : 1/2 < L := by dsimp only [L]; linarith
  have hL' : L ≤ 2 := by dsimp only [L]; linarith only [hU,abs_nonneg x]
  have hy' := h 1 0 (by norm_num) (y/4) (by linarith only [(abs_le.mp hy).1])
    (by linarith only [(abs_le.mp hy).2])
  change (y/4)*(y*1+x*0)-L*(y/4)^2 ≤ U*0^2 at hy'
  have hy0 : y=0 := by
    have hprod := mul_le_mul_of_nonneg_right hL' (sq_nonneg (y/4))
    nlinarith only [hy',hprod]
  have hL0 : 0 < L := (by norm_num : (0 : ℝ) < 1/2).trans hL
  have hden : 0 < 2*L := mul_pos (by norm_num) hL0
  have hB : 1 ≤ 2*L := by
    simpa only [show (2 : ℝ)*(1/2)=1 by norm_num] using
      mul_le_mul_of_nonneg_left hL.le (by norm_num : (0 : ℝ) ≤ 2)
  have ht₀ : -1 ≤ x/(2*L) := (le_div_iff₀ hden).2 (by
    rw [neg_one_mul]
    exact (neg_le_neg hB).trans (abs_le.mp hx).1)
  have ht₁ : x/(2*L) ≤ 1 := (div_le_iff₀ hden).2
    (by simpa only [one_mul] using (abs_le.mp hx).2.trans hB)
  have hprobe := h 0 1 (by norm_num) _ ht₀ ht₁
  change x/(2*L)*(y*0+x*1)-L*(x/(2*L))^2 ≤ U*1^2 at hprobe
  have he : x/(2*L)*(y*0+x*1)-L*(x/(2*L))^2=x^2/(4*L) := by
    field_simp [show L ≠ 0 by linarith]
    <;> ring
  rw [he,one_pow,mul_one] at hprobe
  have hbound := (div_le_iff₀ (show 0 < 4*L by linarith)).1 hprobe
  change x^2 ≤ U*(4*(2-U-|x|)) at hbound
  exact ⟨hy0,by nlinarith only [hbound,sq_abs x]⟩

end Tridisk.MixedDegree
