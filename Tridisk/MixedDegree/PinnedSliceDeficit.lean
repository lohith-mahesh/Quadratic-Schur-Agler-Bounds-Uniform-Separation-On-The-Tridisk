import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-! Real inequalities for the interior-deficit test for the pinned slice envelope. -/

namespace Tridisk.MixedDegree

/-- Width of the admissible deficit after shifting the envelope weights. -/
noncomputable def pinnedSliceDeficit (g a β : ℝ) : ℝ :=
  β * (1 + (2 * a + β) / (g + a * (2 * a + g + β) / (1 - a)))

private theorem pinnedSliceRatio_y_mono (g a β Y Z : ℝ)
    (_ha : 0 ≤ a) (ha' : a ≤ 19 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 3 / 125)
    (hg : 237 / 1000 ≤ g) (hg' : g ≤ 239 / 1000)
    (hY : 0 ≤ Y) (hYZ : Y ≤ Z) (hZ : Z ≤ 2 * a) :
    (Y + β) / (g + Y * (Y + g + β) / (2 * (1 - a))) ≤
      (Z + β) / (g + Z * (Z + g + β) / (2 * (1 - a))) := by
  have hg0 : 0 < g := by linarith
  have hZ0 : 0 ≤ Z := hY.trans hYZ
  have hd : 0 < 2 * (1 - a) := by linarith
  have hdY : 0 < g + Y * (Y + g + β) / (2 * (1 - a)) := by positivity
  have hdZ : 0 < g + Z * (Z + g + β) / (2 * (1 - a)) := by positivity
  apply (div_le_div_iff₀ hdY hdZ).2
  have hcompare : 0 ≤ 2 * (1 - a) * g - Y * Z - β * (Y + Z + g + β) := by
    have lb := mul_le_mul (show (81 : ℝ) / 50 ≤ 2 * (1 - a) by linarith) hg
      (by norm_num) hd.le
    have ub' := mul_le_mul (show Y ≤ 19 / 50 by linarith) (show Z ≤ 19 / 50 by linarith)
      hZ0 (by norm_num)
    have ub := mul_le_mul hβ' (show Y + Z + g + β ≤ 1023 / 1000 by linarith)
      (by positivity) (by norm_num)
    linarith only [lb,ub',ub]
  have H := mul_nonneg (sub_nonneg.mpr hYZ) hcompare
  apply le_of_mul_le_mul_left _ hd
  field_simp [hd.ne']
  nlinarith only [H]

/-- A strict failure of the shifted interior majorant forces a quantitative
upper bound on the constant-term deficit. The two strict inequalities are
the quadratic-form tests at the failing direction. -/
theorem pinnedSliceDeficit_of_interior_failure (g a β X Y r Δ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 19 / 100)
    (hβ : 0 < β) (hβ' : β ≤ 3 / 125)
    (hg : 237 / 1000 ≤ g) (hg' : g ≤ 239 / 1000)
    (hX : Δ ≤ X) (hY : 0 ≤ Y) (hY' : Y ≤ 2 * a)
    (hr : 0 ≤ r) (hr' : r < β)
    (hfail : β < X →
      g * (X - β) < (β - r) * (Y + r) ∧
      (X - β) * (Y + g + β) < 2 * (1 - a) * r) :
    Δ < pinnedSliceDeficit g a β := by
  have hg0 : 0 < g := by linarith
  have hd : 0 < 2 * (1 - a) := by linarith
  have hdY : 0 < g + Y * (Y + g + β) / (2 * (1 - a)) := by positivity
  have hdA : 0 < g + a * (2 * a + g + β) / (1 - a) := by
    have : 0 < 1 - a := by linarith
    positivity
  have hβE : β < pinnedSliceDeficit g a β := by
    unfold pinnedSliceDeficit
    have : 0 < β * ((2 * a + β) / (g + a * (2 * a + g + β) / (1 - a))) := by
      positivity
    linarith only [this]
  by_cases hBX : β < X
  · obtain ⟨hf, hR⟩ := hfail hBX
    have hR' : (X - β) * (Y + g + β) / (2 * (1 - a)) < r :=
      (div_lt_iff₀ hd).2 (by simpa only [mul_comm r] using hR)
    have hterm := mul_le_mul_of_nonneg_left hR'.le hY
    have hterm' := mul_le_mul_of_nonneg_left hr'.le hr
    have hn : (X - β) * (g + Y * (Y + g + β) / (2 * (1 - a))) <
        β * (Y + β) := by
      rw [mul_add, ← mul_div_assoc, show (X-β)*(Y*(Y+g+β)) = Y*((X-β)*(Y+g+β)) by ring,
        mul_div_assoc]
      nlinarith only [hf, hterm, hterm', mul_le_mul_of_nonneg_left hr'.le hβ.le]
    have hx := (lt_div_iff₀ hdY).2 hn
    have hm := pinnedSliceRatio_y_mono g a β Y (2*a) ha ha' hβ.le hβ' hg hg' hY hY' le_rfl
    rw [show 2*a*(2*a+g+β)/(2*(1-a)) = a*(2*a+g+β)/(1-a) by field_simp [show 1-a ≠ 0 by linarith] <;> ring] at hm
    rw [mul_div_assoc] at hx
    have hup := hx.trans_le (mul_le_mul_of_nonneg_left hm hβ.le)
    unfold pinnedSliceDeficit
    linarith only [hX,hup]
  · exact (hX.trans (le_of_not_gt hBX)).trans_lt hβE

private theorem pinnedSliceDeficit_eq (g a β : ℝ) (hg : 0 < g) (ha : 0 ≤ a)
    (ha' : a < 1) (hβ : 0 ≤ β) :
    pinnedSliceDeficit g a β = β * (1 + (2*a+β)*(1-a)/(g+2*a^2+a*β)) := by
  have h1 : 1-a ≠ 0 := by linarith
  have h2 : 0 < g+2*a^2+a*β := by positivity
  have he : g+a*(2*a+g+β)/(1-a) = (g+2*a^2+a*β)/(1-a) := by
    field_simp [h1]
    <;> ring
  unfold pinnedSliceDeficit
  rw [he, div_div_eq_mul_div]

/-- Monotonicity of the width in both parameters on the entire certificate chart. -/
theorem pinnedSliceDeficit_mono (g a A β B : ℝ)
    (hg : 237/1000 ≤ g) (ha : 0 ≤ a) (haA : a ≤ A) (hA : A ≤ 19/100)
    (hβ : 0 ≤ β) (hβB : β ≤ B) (hB : B ≤ 3/125) :
    pinnedSliceDeficit g a β ≤ pinnedSliceDeficit g A B := by
  have hg0 : 0 < g := by linarith
  have hA0 : 0 ≤ A := ha.trans haA
  have ha1 : a < 1 := by linarith
  have hA1 : A < 1 := by linarith
  have hB0 : 0 ≤ B := hβ.trans hβB
  have h1 : 0 < g+2*a^2+a*β := by positivity
  have h2 : 0 < g+2*A^2+A*β := by positivity
  have h3 : 0 < g+2*A^2+A*B := by positivity
  have hpa : (2*a+β)*(1-a)/(g+2*a^2+a*β) ≤
      (2*A+β)*(1-A)/(g+2*A^2+A*β) := by
    apply (div_le_div_iff₀ h1 h2).2
    have hL := mul_le_mul (show (152/125 : ℝ) ≤ 2-2*a-2*A-β by linarith)
      hg (by norm_num) (by linarith)
    have hR := mul_le_mul (show 2*a+β ≤ 101/250 by linarith)
      (show 2*A+β ≤ 101/250 by linarith) (by positivity) (by norm_num)
    have hP : 0 ≤ g*(2-2*a-2*A-β)-(2*a+β)*(2*A+β) := by
      linarith only [hL,hR]
    have he : (2*A+β)*(1-A)*(g+2*a^2+a*β)-(2*a+β)*(1-a)*(g+2*A^2+A*β) =
        (A-a)*(g*(2-2*a-2*A-β)-(2*a+β)*(2*A+β)) := by ring
    linarith only [he,mul_nonneg (sub_nonneg.mpr haA) hP]
  have hpβ : (2*A+β)*(1-A)/(g+2*A^2+A*β) ≤
      (2*A+B)*(1-A)/(g+2*A^2+A*B) := by
    apply (div_le_div_iff₀ h2 h3).2
    have he : (2*A+B)*(1-A)*(g+2*A^2+A*β)-(2*A+β)*(1-A)*(g+2*A^2+A*B) =
        (B-β)*g*(1-A) := by ring
    linarith only [he,mul_nonneg (mul_nonneg (sub_nonneg.mpr hβB) hg0.le)
      (sub_nonneg.mpr hA1.le)]
  rw [pinnedSliceDeficit_eq g a β hg0 ha ha1 hβ, pinnedSliceDeficit_eq g A B hg0 hA0 hA1 hB0]
  have hb : 0 ≤ 1+(2*a+β)*(1-a)/(g+2*a^2+a*β) := by
    have h : 0 ≤ 1-a := sub_nonneg.mpr ha1.le
    positivity
  exact mul_le_mul hβB (add_le_add_left (hpa.trans hpβ) 1) hb hB0

theorem pinnedSliceDeficit_lt (a β : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 19/100)
    (hβ : 0 ≤ β) (hβ' : β ≤ 3/125) :
    pinnedSliceDeficit (11899/50000) a β < 3/50 := by
  apply (pinnedSliceDeficit_mono (11899/50000) a (19/100) β (3/125)
    (by norm_num) ha ha' le_rfl hβ hβ' le_rfl).trans_lt
  norm_num [pinnedSliceDeficit]

/-- If all relevant radii are at most (13/20), the exterior weight shift
is less than (3/125), independently of the numerical perimeter test. -/
theorem pinnedSliceShift_lt (f r : ℝ) (hf : f ≤ 1 / 4) (hr : 0 ≤ r) (hr' : r ≤ 13 / 20) :
    max (f - 11899 / 50000) 0 / (1 - r ^ 2) < 3 / 125 := by
  have hrs : r ^ 2 ≤ (13 / 20 : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 13 / 20 + r by positivity)]
  have hden : 0 < 1 - r ^ 2 := by linarith
  apply (div_lt_iff₀ hden).2
  apply max_lt <;> linarith

end Tridisk.MixedDegree
