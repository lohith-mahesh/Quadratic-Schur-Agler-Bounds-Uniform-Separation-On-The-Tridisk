import Tridisk.MixedDegree.PinnedSliceLens

/-! Lens enlargement and its rational rectangular rescaling. -/

namespace Tridisk.MixedDegree

/-- Vertical slack in the right-hand half of the signed-sum lens. -/
noncomputable def pinnedSliceLensSlack (x U : ℝ) : ℝ :=
  1-x/2-U/2-x^2/(8*U)

/-- The vertical bound increases when the deficit is enlarged at fixed
square coefficient. This proof uses finite differences, not differentiation. -/
theorem pinnedSliceLensSlack_mul_mono (x a Δ e : ℝ) (hx : 0 ≤ x)
    (hΔ : 0 ≤ Δ) (he : Δ ≤ e) (he' : e ≤ 3/50)
    (hU : 0 < 2*a+Δ) (hU' : 2*a+e ≤ 11/25)
    (hL : 0 ≤ pinnedSliceLensSlack x (2*a+Δ)) :
    Δ*pinnedSliceLensSlack x (2*a+Δ) ≤ e*pinnedSliceLensSlack x (2*a+e) := by
  let U := 2*a+Δ
  let V := 2*a+e
  have hUV : U ≤ V := by dsimp [U,V]; linarith
  have hV : 0 < V := hU.trans_le hUV
  change V ≤ 11/25 at hU'
  change 0 ≤ pinnedSliceLensSlack x U at hL
  have hc : 0 < 8*U*V := by positivity
  have hdiv : 0 ≤ x^2/(8*U*V) := by positivity
  have hn : V-U = e-Δ := by dsimp [V,U]; ring
  have hD : pinnedSliceLensSlack x V - pinnedSliceLensSlack x U =
      (e-Δ)*(-1/2+x^2/(8*U*V)) := by
    rw [← hn]
    unfold pinnedSliceLensSlack
    field_simp [show U ≠ 0 from hU.ne',hV.ne']
    <;> ring
  have heq : e*pinnedSliceLensSlack x V - Δ*pinnedSliceLensSlack x U =
      (e-Δ)*(pinnedSliceLensSlack x V + Δ*(-1/2+x^2/(8*U*V))) := by
    calc
      _ = (e-Δ)*pinnedSliceLensSlack x V +
          Δ*(pinnedSliceLensSlack x V-pinnedSliceLensSlack x U) := by ring
      _ = _ := by rw [hD]; ring
  apply sub_nonneg.mp
  change 0 ≤ e*pinnedSliceLensSlack x V-Δ*pinnedSliceLensSlack x U
  rw [heq]
  refine mul_nonneg (sub_nonneg.mpr he) ?_
  by_cases hcase : 2*V ≤ x
  · have hmul := mul_le_mul hUV (le_refl V) hV.le hV.le
    have hxx := mul_nonneg (sub_nonneg.mpr hcase) (show 0 ≤ x+2*V by positivity)
    have hratio : (1/2 : ℝ) ≤ x^2/(8*U*V) := by
      apply (le_div_iff₀ hc).2
      have hh : 4*V^2 ≤ x^2 := by nlinarith only [hxx]
      calc
        (1/2 : ℝ)*(8*U*V) = 4*(U*V) := by ring
        _ ≤ 4*(V*V) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ x^2 := by simpa only [pow_two] using hh
    have hD0 : 0 ≤ pinnedSliceLensSlack x V-pinnedSliceLensSlack x U := by
      rw [hD]
      exact mul_nonneg (sub_nonneg.mpr he) (by linarith)
    exact add_nonneg (by linarith only [hL,hD0]) (mul_nonneg hΔ (by linarith))
  · have hcase' : x ≤ 2*V := (lt_of_not_ge hcase).le
    have hxx := mul_nonneg (sub_nonneg.mpr hcase') (show 0 ≤ 2*V+x by positivity)
    have hre : x^2/(8*V) ≤ V/2 := by
      apply (div_le_iff₀ (show 0 < 8*V by positivity)).2
      calc
        x^2 ≤ 4*V^2 := by nlinarith only [hxx]
        _ = _ := by ring
    have hH : x/2 ≤ V := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
      (by simpa only [mul_comm] using hcase')
    have hSlack : 1-2*V ≤ pinnedSliceLensSlack x V := calc
      _ = 1 - V - V/2 - V/2 := by ring
      _ ≤ (1-x/2-U/2-x^2/(8*V)) + (U/2-V/2) := by
        have ht := sub_le_sub (sub_le_sub_right (sub_le_sub_left hH 1) (V/2)) hre
        convert ht using 1 <;> ring
      _ = _ := by unfold pinnedSliceLensSlack; ring
    have hG : 0 ≤ (1-2*V) - Δ/2 := by linarith only [he,he',hU']
    have hb := add_nonneg (sub_nonneg.mpr hSlack) (mul_nonneg hΔ hdiv)
    calc
      0 ≤ (1-2*V)-Δ/2 := hG
      _ ≤ _ := by nlinarith only [hb]

/-- Outward rational lengths and the lower horizontal shift can only enlarge
the normalized lens used by the polygon certificate. -/
theorem pinnedSliceLens_rescale (x y U Δ Ulo A B : ℝ)
    (hx : 0 ≤ x) (hU : 0 < U) (hΔ : 0 < Δ) (hUlo : 0 ≤ Ulo) (hUlo' : Ulo ≤ U)
    (hA' : 8*U ≤ A^2) (hB' : 8*Δ ≤ B^2)
    (hL : (x+2*U)^2/(8*U)+y^2/(8*Δ) ≤ 1) :
    ((x+2*Ulo)/A)^2+(y/B)^2 ≤ 1 := by
  have heA : ((x+2*Ulo)/A)^2 ≤ (x+2*U)^2/(8*U) := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)) (sq_nonneg A)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hA')
  have heB : (y/B)^2 ≤ y^2/(8*Δ) := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hB'
  exact (add_le_add heA heB).trans hL

end Tridisk.MixedDegree
