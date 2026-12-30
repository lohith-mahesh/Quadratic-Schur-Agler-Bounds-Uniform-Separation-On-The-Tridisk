import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-!
# First coefficient at a large constant

Two conjugate points on the circle give the sharp disk coefficient inequality.
The opposite imaginary projections cancel the unknown second coefficient.
-/

namespace Tridisk.ContactGeometry

open Complex
open scoped ComplexConjugate

private theorem norm_mk_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  have H : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x * x + y * y = 1
    simpa only [pow_two] using h
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

/-- The sharp first-coefficient inequality for a disk-contractive quadratic
with nonnegative real constant and linear coefficients. -/
theorem diskFirstCoefficient_le (u b : ℝ) (d : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(((u + u ^ 3) / 2 : ℝ) : ℂ) + (b : ℂ) * z + d * z ^ 2‖ ≤ 1) :
    b ≤ (1 - u ^ 2) * Real.sqrt (1 + u ^ 2) := by
  let R := Real.sqrt (1 + u ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  let x := u / R
  let y := 1 / R
  let z : ℂ := ⟨x, y⟩
  let w : ℂ := ⟨x, -y⟩
  let a : ℝ := (u + u ^ 3) / 2
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    rw [div_pow, div_pow, ← add_div, hR2]
    field_simp
    ring
  have hz : ‖z‖ = 1 := norm_mk_one x y hxy
  have hw : ‖w‖ = 1 := norm_mk_one x (-y) (by nlinarith)
  have hzw : z * w = 1 := by
    apply Complex.ext <;> simp [z, w, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have ht (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzw : z * w = 1) :
      ‖(a : ℂ) * w ^ 2 + (b : ℂ) * w + d‖ ≤ 1 := by
    have E : (a : ℂ) * w ^ 2 + (b : ℂ) * w + d =
        ((a : ℂ) + (b : ℂ) * z + d * z ^ 2) * w ^ 2 := by
      calc
        _ = (a : ℂ) * w ^ 2 + (b : ℂ) * w * (z * w) + d * (z * w) ^ 2 := by simp [hzw]
        _ = _ := by ring
    rw [E, norm_mul, norm_pow, hw, one_pow, mul_one]
    exact h z hz
  have hp := Complex.abs_im_le_norm ((a : ℂ) * z ^ 2 + (b : ℂ) * z + d)
  have hm := Complex.abs_im_le_norm ((a : ℂ) * w ^ 2 + (b : ℂ) * w + d)
  have Ep : (((a : ℂ) * z ^ 2 + (b : ℂ) * z + d) : ℂ).im =
      2 * a * x * y + b * y + d.im := by
    simp [z, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have Em : (((a : ℂ) * w ^ 2 + (b : ℂ) * w + d) : ℂ).im =
      -(2 * a * x * y + b * y) + d.im := by
    simp [w, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 := (abs_le.mp ((Ep ▸ hp).trans (ht w z hw hz (by rw [mul_comm, hzw])))).2
  have h2 := (abs_le.mp ((Em ▸ hm).trans (ht z w hz hw hzw))).1
  have hk : 2 * a * x * y + b * y ≤ 1 := by linarith
  have ha : 2 * a * x * y = u ^ 2 := by
    dsimp [a, x, y]
    field_simp [ne_of_gt hR]
    rw [← pow_two R, hR2]
    ring
  rw [ha] at hk
  have hb : b / R ≤ 1 - u ^ 2 := by
    change u ^ 2 + b * (1 / R) ≤ 1 at hk
    rwa [div_eq_mul_one_div, le_sub_iff_add_le, add_comm]
  exact (div_le_iff₀ hR).mp hb

/-- The first coefficient estimate is attained on the entire parameter
interval. A square on the circle gives both the upper bound and equality. -/
theorem diskFirstCoefficient_attained (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let a : ℝ := (u + u^3)/2
    let b : ℝ := (1-u^2)*Real.sqrt (1+u^2)
    let d : ℝ := (u^3-u)/2
    (∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+(b : ℂ)*z+(d : ℂ)*z^2‖ ≤ 1) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(a : ℂ)+(b : ℂ)*z+(d : ℂ)*z^2‖ = 1 := by
  intro a b d
  let R := Real.sqrt (1+u^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R^2=1+u^2 := Real.sq_sqrt (by positivity)
  have hu2 : u^2 ≤ 1 := by
    simpa using (sq_le_sq₀ hu zero_le_one).mpr hu'
  have hB (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(a : ℂ)+(b : ℂ)*z+(d : ℂ)*z^2‖^2 =
        1-u^2*(1-u^2)*(R*z.re-u)^2 := by
    let v := conj z
    have hv : ‖v‖ = 1 := by simpa [v] using hz
    have hzn : Complex.normSq z=1 := by rw [Complex.normSq_eq_norm_sq,hz]; norm_num
    have hunit : z*v=1 := by simp [v, Complex.mul_conj, hzn]
    have he : ((a : ℂ)+(b : ℂ)*z+(d : ℂ)*z^2)*v = (a : ℂ)*v+(b : ℂ)+(d : ℂ)*z := by
      calc
        _ = (a : ℂ)*v + (b : ℂ)*(z*v) + (d : ℂ)*z*(z*v) := by ring
        _ = _ := by simp [hunit]
    have hre : ((a : ℂ)*v+(b : ℂ)+(d : ℂ)*z).re = b + u^3*z.re := by
      simp [v, Complex.add_re, Complex.mul_re]
      dsimp [a,d]
      ring
    have him : ((a : ℂ)*v+(b : ℂ)+(d : ℂ)*z).im = -u*z.im := by
      simp [v, Complex.add_im, Complex.mul_im]
      dsimp [a,d]
      ring
    have hf : ‖((a : ℂ)+(b : ℂ)*z+(d : ℂ)*z^2)*v‖^2 = 1-u^2*(1-u^2)*(R*z.re-u)^2 := by
      rw [he, Complex.sq_norm, Complex.normSq_apply, hre, him, ← pow_two, ← pow_two,
        mul_pow, neg_sq]
      have hzy : z.im^2 = 1-z.re^2 := by
        rw [Complex.normSq_apply] at hzn
        nlinarith
      rw [hzy]
      change (b+u^3*z.re)^2+u^2*(1-z.re^2) = _
      change ((1-u^2)*R + u^3*z.re)^2+u^2*(1-z.re^2) = _
      linear_combination ((1-u^2)^2 + u^2*(1-u^2)*z.re^2)*hR2
    simpa only [norm_mul,hv,mul_one] using hf
  constructor
  · intro z hz
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hB z hz]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu2)) (sq_nonneg (R*z.re-u))]
  let z : ℂ := ⟨u/R,1/R⟩
  have hz : ‖z‖ = 1 := norm_mk_one _ _ (by
    rw [div_pow,div_pow,← add_div,hR2]
    field_simp
    ring)
  refine ⟨z,hz,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_⟩
  rw [hB z hz]
  have hZ : R*z.re=u := by dsimp [z]; exact mul_div_cancel₀ u hR.ne'
  rw [hZ,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,one_pow]

/-- Uniform rational bound on the ratio of the first two coefficients above
the dominant-constant threshold. -/
theorem dominantDiskFirstCoefficient_le (a b : ℝ)
    (ha : 109853 / 128000 ≤ a) (ha' : a ≤ 1) (d : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ) + (b : ℂ) * z + d * z ^ 2‖ ≤ 1) :
    b ≤ (23 / 100) * a := by
  let f : ℝ → ℝ := fun u => (u + u ^ 3) / 2
  have hf : Continuous f := by fun_prop
  have h0 : f 0 ≤ a := by dsimp [f]; norm_num; linarith
  have h1 : a ≤ f 1 := by simpa [f] using ha'
  have hm : a ∈ Set.Icc (f 0) (f 1) := ⟨h0, h1⟩
  obtain ⟨u, ⟨hu, hu'⟩, hu_eq⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn hm
  change (u + u ^ 3) / 2 = a at hu_eq
  by_cases huv : u < 37 / 40
  · have hp : 0 < (37 / 40 - u) * (u ^ 2 + (37 / 40) * u + (37 / 40) ^ 2) :=
      mul_pos (sub_pos.mpr huv) (by positivity)
    nlinarith
  push_neg at huv
  have hb := diskFirstCoefficient_le u b d (by simpa only [hu_eq] using h)
  let R := Real.sqrt (1 + u ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hU2 : (37 / 40 : ℝ) ^ 2 ≤ u ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ u + 37 / 40 by positivity)]
  have hRlo : (34 / 25 : ℝ) ≤ R := by nlinarith
  have hD : (37 / 40) * (34 / 25) ≤ u * R := mul_le_mul huv hRlo (by norm_num) hu
  have hE : 2 * (1 - u ^ 2) ≤ (23 / 100) * (u * R) := by linarith
  have hF := mul_le_mul_of_nonneg_right hE hR
  change b ≤ (1 - u ^ 2) * R at hb
  have hmul : u * R * R = u * (1 + u ^ 2) := by rw [mul_assoc, ← pow_two, hR2]
  nlinarith

end Tridisk.ContactGeometry
