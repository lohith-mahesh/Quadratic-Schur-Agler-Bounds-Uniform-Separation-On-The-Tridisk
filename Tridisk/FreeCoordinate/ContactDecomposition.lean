import Mathlib.Data.Complex.Norm
import Mathlib.Tactic

/-! Weighted variance at a common torus contact. If a two-sided average has
vanishing directional second variation, every positive-weight constituent
with nonpositive variation has the same vanishing variation. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

noncomputable def weighted (μ : ι → ℝ) (x : ι → ℂ) : ℂ :=
  ∑ i, (μ i : ℂ) * x i

theorem weighted_re (μ : ι → ℝ) (x : ι → ℂ) :
    (weighted μ x).re = ∑ i, μ i * (x i).re := by
  simp [weighted, Complex.re_sum, Complex.mul_re]

theorem weighted_im (μ : ι → ℝ) (x : ι → ℂ) :
    (weighted μ x).im = ∑ i, μ i * (x i).im := by
  simp [weighted, Complex.im_sum, Complex.mul_im]

theorem weighted_variance (μ : ι → ℝ) (x : ι → ℂ) (hμ : ∑ i, μ i = 1) :
    ∑ i, μ i * Complex.normSq (x i - weighted μ x) =
      (∑ i, μ i * Complex.normSq (x i)) - Complex.normSq (weighted μ x) := by
  have hcoord (a : ι → ℝ) (m : ℝ) (hm : ∑ i, μ i * a i = m) :
      ∑ i, μ i * ((a i - m) * (a i - m)) = (∑ i, μ i * (a i * a i)) - m * m := by
    calc
      _ = ∑ i, (μ i * (a i * a i) - (2 * m) * (μ i * a i) + (m * m) * μ i) := by
        congr 1
        ext i
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hμ]
        ring
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mul_add,
    Finset.sum_add_distrib]
  rw [hcoord (fun i => (x i).re) _ (weighted_re μ x).symm,
    hcoord (fun i => (x i).im) _ (weighted_im μ x).symm]
  ring

/-- At a prescribed common contact value, these two jets give the directional
second derivative of the squared modulus. -/
noncomputable def modulusSecond (value tangent acceleration : ℂ) : ℝ :=
  2 * ((conj value * acceleration).re + Complex.normSq tangent)

theorem weighted_modulusSecond (μ : ι → ℝ) (v : ℂ) (x y : ι → ℂ) (hμ : ∑ i, μ i = 1) :
    modulusSecond v (weighted μ x) (weighted μ y) =
      (∑ i, μ i * modulusSecond v (x i) (y i)) -
        2 * ∑ i, μ i * Complex.normSq (x i - weighted μ x) := by
  rw [weighted_variance μ x hμ]
  have hlin : (conj v * weighted μ y).re = ∑ i, μ i * (conj v * y i).re := by
    have h : conj v * weighted μ y = weighted μ (fun i => conj v * y i) := by
      simp only [weighted, Finset.mul_sum]
      congr 1
      ext i
      ring
    rw [h, weighted_re]
  unfold modulusSecond
  have hsplit :
      (∑ i, μ i * (2 * ((conj v * y i).re + Complex.normSq (x i)))) =
        2 * ((∑ i, μ i * (conj v * y i).re) + ∑ i, μ i * Complex.normSq (x i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    ext i
    ring
  rw [hlin, hsplit]
  ring

theorem null_contact_constituents (μ : ι → ℝ) (v : ℂ) (x y : ι → ℂ)
    (hμ : ∑ i, μ i = 1) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hn : ∀ i, modulusSecond v (x i) (y i) ≤ 0)
    (hz : modulusSecond v (weighted μ x) (weighted μ y) = 0) :
    ∀ i, 0 < μ i → modulusSecond v (x i) (y i) = 0 := by
  have hV : 0 ≤ ∑ i, μ i * Complex.normSq (x i - weighted μ x) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ₀ i) (Complex.normSq_nonneg _)
  have hB : 0 ≤ ∑ i, -(μ i * modulusSecond v (x i) (y i)) :=
    Finset.sum_nonneg fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hμ₀ i) (hn i))
  rw [weighted_modulusSecond μ v x y hμ] at hz
  rw [Finset.sum_neg_distrib] at hB
  have hzero : ∑ i, μ i * modulusSecond v (x i) (y i) = 0 := by linarith only [hV, hB, hz]
  intro i hi
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hμ₀ j) (hn j)))).mp
      (by rw [Finset.sum_neg_distrib, hzero, neg_zero]) i (Finset.mem_univ i)
  exact (mul_eq_zero.mp (neg_eq_zero.mp hprod)).resolve_left hi.ne'

end Tridisk.FreeCoordinate
