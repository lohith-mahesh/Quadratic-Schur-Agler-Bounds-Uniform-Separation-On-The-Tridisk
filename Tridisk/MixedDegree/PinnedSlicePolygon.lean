import Tridisk.MixedDegree.PinnedSliceLens
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Complex.Basic

/-! Soundness of a circumscribed tangent polygon for a normalized lens. -/

namespace Tridisk.MixedDegree

open Complex

/-- Each unit first-quadrant direction yields a valid supporting half-plane
for the normalized shifted lens. -/
theorem pinnedSliceLens_tangent_le (x y c p q : ℝ)
    (hL : (|x|+c)^2+y^2 ≤ 1)
    (hunit : p^2+q^2 = 1) :
    p*(|x|+c)+q*|y| ≤ 1 := by
  have hh := sq_nonneg (p*|y|-q*(|x|+c))
  have hab : |y|^2 = y^2 := sq_abs _
  have he : (p*(|x|+c)+q*|y|)^2 + (p*|y|-q*(|x|+c))^2 =
      (p^2+q^2)*((|x|+c)^2+|y|^2) := by ring
  rw [hunit,one_mul,hab] at he
  exact (le_abs_self _).trans (by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
    rw [sq_abs,one_pow]
    linarith only [hh,he,hL])

private theorem mix_complex_eq (z w : ℂ) (a b : ℝ) :
    a • z + b • w = ⟨a*z.re+b*w.re, a*z.im+b*w.im⟩ := by
  apply Complex.ext <;> simp [Complex.real_smul]

private theorem convexHull_mem_of_vertical_segment (V : Set ℂ) (x y h : ℝ)
    (h0 : 0 ≤ h) (hy : |y| ≤ h)
    (hTop : (⟨x,h⟩ : ℂ) ∈ convexHull ℝ V) (hBot : (⟨x,-h⟩ : ℂ) ∈ convexHull ℝ V) :
    (⟨x,y⟩ : ℂ) ∈ convexHull ℝ V := by
  by_cases hZ : h = 0
  · have hY := abs_eq_zero.mp (le_antisymm (hZ ▸ hy) (abs_nonneg y))
    simpa [hY,hZ] using hTop
  have hP : 0 < h := lt_of_le_of_ne h0 (Ne.symm hZ)
  let a := (h+y)/(2*h)
  have ha : 0 ≤ a := div_nonneg (by linarith only [(abs_le.mp hy).1]) (by positivity)
  have ha' : a ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [(abs_le.mp hy).2])
  have he : a+(1-a)=1 := by ring
  have hh := convex_convexHull ℝ V hTop hBot ha (sub_nonneg.mpr ha') he
  rw [mix_complex_eq] at hh
  convert hh using 1
  apply Complex.ext
  · change x = a*x+(1-a)*x
    ring
  · change y = a*h+(1-a)*(-h)
    dsimp [a]
    field_simp [hZ]
    <;> ring

/-- One tangent chord supplies a convex-hull witness for every lens point
whose nonnegative real coordinate lies between its two endpoints. -/
theorem pinnedSliceLens_mem_convexHull_of_tangent_chord
    (V : Set ℂ) (x y c p q x₀ x₁ y₀ y₁ : ℝ)
    (hL : (|x|+c)^2+y^2 ≤ 1) (hx : 0 ≤ x)
    (hq : 0 < q) (hunit : p^2+q^2=1)
    (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁)
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁)
    (ht₀ : p*(x₀+c)+q*y₀=1) (ht₁ : p*(x₁+c)+q*y₁=1)
    (hV₀ : (⟨x₀,y₀⟩ : ℂ) ∈ V) (hV₁ : (⟨x₁,y₁⟩ : ℂ) ∈ V)
    (hVr₀ : (⟨x₀,-y₀⟩ : ℂ) ∈ V) (hVr₁ : (⟨x₁,-y₁⟩ : ℂ) ∈ V) :
    (⟨x,y⟩ : ℂ) ∈ convexHull ℝ V := by
  have htan := pinnedSliceLens_tangent_le x y c p q hL hunit
  rw [abs_of_nonneg hx] at htan
  by_cases heq : x₀ = x₁
  · have ex : x = x₀ := le_antisymm (heq ▸ h₁) h₀
    subst x
    have hY : |y| ≤ y₀ := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [htan,ht₀]
    exact convexHull_mem_of_vertical_segment _ _ _ _ hy₀ hY
      (subset_convexHull _ _ hV₀) (subset_convexHull _ _ hVr₀)
  have hΔ : 0 < x₁-x₀ := sub_pos.mpr (lt_of_le_of_ne (h₀.trans h₁) heq)
  let a := (x₁-x)/(x₁-x₀)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₁) hΔ.le
  have ha' : a ≤ 1 := (div_le_one hΔ).2 (by linarith)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hs : a+(1-a)=1 := by ring
  have hxEq : x = a*x₀+(1-a)*x₁ := by
    dsimp [a]
    field_simp [hΔ.ne']
    <;> ring
  let H := a*y₀+(1-a)*y₁
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have ht : p*(x+c)+q*H = 1 := by
    have hei : p*(x+c)+q*H =
        a*(p*(x₀+c)+q*y₀)+(1-a)*(p*(x₁+c)+q*y₁) := by
      rw [hxEq]
      dsimp [H]
      ring
    rw [hei,ht₀,ht₁,mul_one,mul_one,hs]
  have hY : |y| ≤ H := le_of_mul_le_mul_left (by linarith only [htan,ht]) hq
  have hc := convex_convexHull ℝ V
  have hTop := hc (subset_convexHull _ _ hV₀) (subset_convexHull _ _ hV₁) ha hb hs
  have hBot := hc (subset_convexHull _ _ hVr₀) (subset_convexHull _ _ hVr₁) ha hb hs
  rw [mix_complex_eq,← hxEq] at hTop hBot
  have hB : a*(-y₀)+(1-a)*(-y₁) = -H := by dsimp [H]; ring
  rw [hB] at hBot
  exact convexHull_mem_of_vertical_segment _ _ _ _ hH hY hTop hBot

/-- Rational parametrization produces a unit first-quadrant direction. -/
theorem pinnedSliceTangent_unit (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (1-t^2)/(1+t^2) ∧ 0 ≤ 2*t/(1+t^2) ∧
      ((1-t^2)/(1+t^2))^2+(2*t/(1+t^2))^2=1 := by
  have hh : 0 < 1+t^2 := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by positivity)
  have hn : 0 ≤ 1-t^2 := by nlinarith only [hprod]
  refine ⟨div_nonneg hn hh.le, by positivity,?_⟩
  field_simp [hh.ne']
  <;> ring

end Tridisk.MixedDegree
