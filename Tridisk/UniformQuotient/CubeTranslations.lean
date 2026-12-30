import Tridisk.UniformQuotient.MarkedEdges
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic

/-! Truncated translations on the finite cube form a commuting family. -/

namespace Tridisk.Ray

open scoped Matrix BigOperators

abbrev Cube (M : ℕ) := Coordinate → Fin (M + 1)

abbrev cubePoint {M : ℕ} (p : Cube M) : Point := fun i => (p i).val

theorem cubePoint_injective {M : ℕ} : Function.Injective (cubePoint (M := M)) := by
  intro p q h
  funext i
  exact Fin.ext (congrFun h i)

theorem cubePoint_le {M : ℕ} (q : Cube M) (i : Coordinate) : cubePoint q i ≤ M := by
  exact Nat.le_of_lt_succ (q i).isLt

def cubeOfPoint {M : ℕ} (p : Point) (hp : ∀ i, p i ≤ M) : Cube M :=
  fun i => ⟨p i, Nat.lt_succ_of_le (hp i)⟩

@[simp] theorem cubePoint_cubeOfPoint {M : ℕ} (p : Point) (h : ∀ i, p i ≤ M) :
    cubePoint (cubeOfPoint p h) = p := rfl

def rayLimit (n : ℕ) : ℕ := 2 * 4 ^ (n ^ 3 - 1) + 1

theorem exponent_le_rayLimit {n : ℕ} (s : Leaf n) (i : Coordinate) : exponent s i ≤ rayLimit n := by
  have h := rank_lt i s
  have hc : ((n : ℤ) ^ 3) = ((n ^ 3 : ℕ) : ℤ) := by norm_cast
  rw [hc] at h
  have hl : (rank i s).toNat ≤ n ^ 3 - 1 := by omega
  have hp : 4 ^ ((rank i s).toNat) ≤ 4 ^ (n ^ 3 - 1) := Nat.pow_le_pow_right (by decide) hl
  unfold exponent height rayLimit
  omega

noncomputable def weightFactor (w : Point → ℝ) (p q : Point) : ℂ :=
  ((Real.sqrt (w q) / Real.sqrt (w p) : ℝ) : ℂ)

theorem weightFactor_comp {w : Point → ℝ} (hw : ∀ p, 0 < w p) (p q r : Point) :
    weightFactor w q r * weightFactor w p q = weightFactor w p r := by
  unfold weightFactor
  rw [← Complex.ofReal_mul]
  congr 1
  have hq := (Real.sqrt_pos.mpr (hw q)).ne'
  have hp := (Real.sqrt_pos.mpr (hw p)).ne'
  field_simp

@[simp] theorem weightFactor_self {w : Point → ℝ} (hw : ∀ p, 0 < w p) (p : Point) :
    weightFactor w p p = 1 := by
  simp [weightFactor, div_self (Real.sqrt_pos.mpr (hw p)).ne']

noncomputable def translation (M : ℕ) (w : Point → ℝ) (μ : Point) :
    Matrix (Cube M) (Cube M) ℂ :=
  fun q p =>
    if cubePoint q = cubePoint p + μ then weightFactor w (cubePoint p) (cubePoint q) else 0

theorem translation_zero {M : ℕ} {w : Point → ℝ} (hw : ∀ p, 0 < w p) :
    translation M w 0 = 1 := by
  ext q p
  by_cases h : q = p
  · subst q
    simp [translation, hw]
  · simp [translation, show cubePoint q ≠ cubePoint p from fun he => h (cubePoint_injective he),
      Matrix.one_apply, h]

theorem translation_mul {M : ℕ} {w : Point → ℝ} (hw : ∀ p, 0 < w p) (μ ν : Point) :
    translation M w μ * translation M w ν = translation M w (μ + ν) := by
  classical
  ext q p
  rw [Matrix.mul_apply]
  by_cases h : cubePoint q = cubePoint p + (μ + ν)
  · have hr (i : Coordinate) : (cubePoint p + ν) i ≤ M := by
      have hqi := cubePoint_le q i
      rw [h] at hqi
      change cubePoint p i + ν i ≤ M
      change cubePoint p i + (μ i + ν i) ≤ M at hqi
      omega
    let r := cubeOfPoint (cubePoint p + ν) hr
    have hqr : cubePoint q = cubePoint r + μ := by
      rw [h]
      change cubePoint p + (μ + ν) = (cubePoint p + ν) + μ
      abel
    rw [Finset.sum_eq_single r]
    · have hrp : cubePoint r = cubePoint p + ν := rfl
      simp only [translation, if_pos hqr, if_pos hrp, if_pos h, weightFactor_comp hw]
    · intro s _ hs
      have hep : cubePoint s ≠ cubePoint p + ν := fun he =>
        hs (cubePoint_injective he)
      simp [translation, hep]
    · simp
  · rw [show translation M w (μ + ν) q p = 0 by simp [translation, h]]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hqr : cubePoint q = cubePoint r + μ
    · have hrp : cubePoint r ≠ cubePoint p + ν := fun hr =>
        h (by rw [hqr, hr]; abel)
      simp [translation, hrp]
    · simp [translation, hqr]

theorem translation_commute {M : ℕ} {w : Point → ℝ} (hw : ∀ p, 0 < w p) (μ ν : Point) :
    Commute (translation M w μ) (translation M w ν) := by
  show translation M w μ * translation M w ν = translation M w ν * translation M w μ
  rw [translation_mul hw, translation_mul hw, add_comm]

theorem translation_eq_zero_of_sum_large {M : ℕ} {w : Point → ℝ} (μ : Point)
    (hlarge : 3 * M < ∑ i, μ i) : translation M w μ = 0 := by
  ext q p
  have h : cubePoint q ≠ cubePoint p + μ := by
    intro he
    have h₁ (i : Coordinate) : μ i ≤ M := by
      have hq := cubePoint_le q i
      rw [he] at hq
      change cubePoint p i + μ i ≤ M at hq
      omega
    have h₂ : (∑ i, μ i) ≤ ∑ _ : Coordinate, M :=
      Finset.sum_le_sum fun i _ => h₁ i
    simp at h₂
    omega
  simp [translation, h]

end Tridisk.Ray

