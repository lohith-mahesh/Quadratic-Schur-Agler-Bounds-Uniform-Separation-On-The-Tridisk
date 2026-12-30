import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Real inequalities turning scalar sign probes and Taylor remainders
into the coefficient estimates at a flat contact. -/

namespace Tridisk.ContactGeometry

/-- A contact sign probe controls its imaginary part in terms of the
radial slopes and the Hessian contribution. -/
theorem flatContact_signEstimate (s k v e : ℝ) (he : 0 ≤ e)
    (hk : k / 2 ≤ e^2) (h : (-1 + 2 * (s - 1)^2 + 4*k)^2 + (4*v)^2 ≤ 1) :
    |v| ≤ |s-1|/2 + e := by
  have hv : v^2 ≤ (s - 1)^2 / 4 + k / 2 := by
    nlinarith [sq_nonneg (2 * (s - 1)^2 + 4*k)]
  have hle : |v|^2 ≤ (|s-1|/2 + e)^2 := by
    rw [sq_abs]
    nlinarith [sq_abs (s-1), mul_nonneg (abs_nonneg (s-1)) he]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hle)

/-- Compare the Taylor polynomial and its opposite-direction polynomial.
The coefficient denoted by `c` is half the scalar cubic coefficient. -/
theorem flatContact_cubicEstimate (B k c h : ℝ) (hh : 0 < h)
    (hp : 1 - 2*k*h^2 + 2*c*h^3 ≤ 1 + B*h^4)
    (hm : 1 - 2*k*h^2 - 2*c*h^3 ≤ 1 + B*h^4) :
    |c| ≤ k / h + (B/2)*h := by
  apply abs_le.mpr
  constructor
  · have hdiv : -c ≤ k / h + (B/2)*h := by
      rw [← mul_le_mul_right (show 0 < 2*h^3 by positivity)]
      have hEq : (k / h + (B/2)*h) * (2*h^3) = 2*k*h^2 + B*h^4 := by
        field_simp
        ring
      rw [hEq]
      linarith only [hm]
    linarith only [hdiv]
  · rw [← mul_le_mul_right (show 0 < 2*h^3 by positivity)]
    have hEq : (k / h + (B/2)*h) * (2*h^3) = 2*k*h^2 + B*h^4 := by
      field_simp
      ring
    rw [hEq]
    linarith only [hp]

theorem flatContact_cubic_eq_zero (B c : ℝ) (hB : 0 ≤ B)
    (hp : ∀ h > (0 : ℝ), 1 + 2*c*h^3 ≤ 1 + B*h^4)
    (hm : ∀ h > (0 : ℝ), 1 - 2*c*h^3 ≤ 1 + B*h^4) : c = 0 := by
  by_contra hn
  have ha : 0 < |c| := abs_pos.mpr hn
  let h : ℝ := |c| / (B+1)
  have hh : 0 < h := by dsimp [h]; positivity
  have hbound := flatContact_cubicEstimate B 0 c h hh (by simpa using hp h hh)
    (by simpa using hm h hh)
  have hpos : 0 < B+1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hbound hpos.le
  simp only [zero_div, zero_add, h] at hmul
  have he : B / 2 * (|c| / (B+1)) * (B+1) = B / 2 * |c| := by
    field_simp [hpos.ne']
    ring
  rw [he] at hmul
  nlinarith [mul_nonneg hB ha.le]

theorem nearFlatContact_pureCubicEstimate (k c : ℝ) (hk : k ≤ 1 / 10^18)
    (hp : ∀ h > (0 : ℝ), 1 - 2*k*h^2 + 2*c*h^3 ≤ 1 + (200/3)*h^4)
    (hm : ∀ h > (0 : ℝ), 1 - 2*k*h^2 - 2*c*h^3 ≤ 1 + (200/3)*h^4) :
    |c| ≤ 12 / 10^9 := by
  let h : ℝ := 2 / 10^10
  have hh : 0 < h := by norm_num [h]
  have hb := flatContact_cubicEstimate (200/3) k c h hh (hp h hh) (hm h hh)
  have hk' := div_le_div_of_nonneg_right hk hh.le
  norm_num [h] at hb hk' ⊢
  linarith

theorem nearFlatContact_pairCubicEstimate (k c : ℝ) (hk : k ≤ 2 / 10^18)
    (hp : ∀ h > (0 : ℝ), 1 - 2*k*h^2 + 2*c*h^3 ≤ 1 + (3200/3)*h^4)
    (hm : ∀ h > (0 : ℝ), 1 - 2*k*h^2 - 2*c*h^3 ≤ 1 + (3200/3)*h^4) :
    |c| ≤ 66 / 10^9 := by
  let h : ℝ := 6 / 10^11
  have hh : 0 < h := by norm_num [h]
  have hb := flatContact_cubicEstimate (3200/3) k c h hh (hp h hh) (hm h hh)
  have hk' := div_le_div_of_nonneg_right hk hh.le
  norm_num [h] at hb hk' ⊢
  linarith

theorem flatContact_mixedCubicEstimate (p m q c e : ℝ)
    (h : 2*(c+q) = p-m) (hp : |p| ≤ 66*e) (hm : |m| ≤ 66*e)
    (hq : |q| ≤ 12*e) : |c| ≤ 78*e := by
  have hc : c = (p-m)/2-q := by linarith
  rw [hc]
  have hsub : |p-m| ≤ |p| + |m| := by simpa [sub_eq_add_neg] using abs_add_le p (-m)
  have ht : |(p-m)/2-q| ≤ |(p-m)/2| + |q| := by
    simpa [sub_eq_add_neg] using abs_add_le ((p-m)/2) (-q)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  linarith

end Tridisk.ContactGeometry

