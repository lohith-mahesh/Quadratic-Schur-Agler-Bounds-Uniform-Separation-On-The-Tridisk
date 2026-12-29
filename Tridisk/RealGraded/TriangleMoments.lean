import Tridisk.Foundations.Constants
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Finite conjugation-symmetric measures and their two moments. -/

namespace Tridisk.RealGraded

open Complex
open scoped ComplexConjugate

/-- The unscaled mass, the normalized distribution, and two moment identities.
The real matrix N is the Hermitian moment of the normalized distribution. -/
structure TriangleMeasure (Ω : Type) [Fintype Ω]
    (C : Fin 3 → Fin 3 → ℝ) where
  mass : ℝ
  mass_lower : 1 ≤ mass
  mass_upper : mass ≤ gamma
  weight : Ω → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_sum : ∑ a, weight a = 1
  z : Ω → Fin 3 → ℂ
  norm_z : ∀ a i, ‖z a i‖ = 1
  covariance : Fin 3 → Fin 3 → ℝ
  bilinear : ∀ i j, (mass : ℂ) * ∑ a, (weight a : ℂ) * (z a i * z a j) = (C i j : ℂ)
  hermitian : ∀ i j, ∑ a, (weight a : ℂ) * (z a i * conj (z a j)) = (covariance i j : ℂ)

def triangleEntries (e : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 1 else 1 - e i - e j

private noncomputable def trianglePoint (ζ : ℂ) (t : Fin 3 → ℂ) (a i : Fin 3) : ℂ :=
  t a * if a = i then ζ else -1

private noncomputable def conjugatePoint (z : Fin 3 → Fin 3 → ℂ) (a : Fin 3 × Bool)
    (i : Fin 3) : ℂ :=
  if a.2 then conj (z a.1 i) else z a.1 i

private theorem pair_average_bilinear (z : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℝ)
    (i j : Fin 3) :
    (∑ a : Fin 3 × Bool, (w a.1 / 2 : ℝ) *
        (conjugatePoint z a i * conjugatePoint z a j) : ℂ) =
      ((∑ a, w a * (z a i * z a j).re : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, conjugatePoint, Bool.false_eq_true, if_false, if_true, ← map_mul,
    ← Complex.ofReal_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

private theorem pair_average_hermitian (z : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℝ)
    (i j : Fin 3) :
    (∑ a : Fin 3 × Bool, (w a.1 / 2 : ℝ) *
        (conjugatePoint z a i * conj (conjugatePoint z a j)) : ℂ) =
      ((∑ a, w a * (z a i * conj (z a j)).re : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, conjugatePoint, Bool.false_eq_true, if_false, if_true,
    ← Complex.ofReal_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

private theorem trianglePoint_bilinear (ζ : ℂ) (t : Fin 3 → ℂ)
    (κ v : ℝ) (e w : Fin 3 → ℝ)
    (hζ : ‖ζ‖ = 1)
    (ht : ∀ a, (w a : ℂ) * t a ^ 2 = (⟨κ * e a, v⟩ : ℂ) * conj ζ)
    (a i j : Fin 3) :
    w a * (trianglePoint ζ t a i * trianglePoint ζ t a j).re =
      if a = i ∧ a = j then κ * e a * ζ.re - v * ζ.im
      else if a = i ∨ a = j then -(κ * e a)
      else κ * e a * ζ.re + v * ζ.im := by
  have hn : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ, one_pow]
    simp
  have hξ (x y : ℂ) :
      (w a : ℂ) * (t a * x * (t a * y)) =
        ((⟨κ * e a, v⟩ : ℂ) * conj ζ) * (x * y) := by
    rw [← ht]
    ring
  rw [← show ((w a : ℂ) *
      (trianglePoint ζ t a i * trianglePoint ζ t a j)).re =
        w a * (trianglePoint ζ t a i * trianglePoint ζ t a j).re by simp [Complex.mul_re]]
  by_cases hi : a = i <;> by_cases hj : a = j
  · simp only [trianglePoint, if_pos hi, if_pos hj, if_pos (And.intro hi hj), hξ]
    rw [show ((⟨κ * e a, v⟩ : ℂ) * conj ζ) * (ζ * ζ) = (⟨κ * e a, v⟩ : ℂ) * ζ by
      calc
        _ = (⟨κ * e a, v⟩ : ℂ) * ((conj ζ * ζ) * ζ) := by ring
        _ = _ := by rw [hn, one_mul]]
    rfl
  · simp only [trianglePoint, if_pos hi, if_neg hj, if_neg (fun h : a = i ∧ a = j => hj h.2),
      if_pos (Or.inl hi : a = i ∨ a = j), hξ]
    rw [show ((⟨κ * e a, v⟩ : ℂ) * conj ζ) * (ζ * -1) = -(⟨κ * e a, v⟩ : ℂ) by
      calc
        _ = -((⟨κ * e a, v⟩ : ℂ) * (conj ζ * ζ)) := by ring
        _ = _ := by rw [hn, mul_one]]
    rfl
  · simp only [trianglePoint, if_neg hi, if_pos hj, if_neg (fun h : a = i ∧ a = j => hi h.1),
      if_pos (Or.inr hj : a = i ∨ a = j), hξ]
    rw [show ((⟨κ * e a, v⟩ : ℂ) * conj ζ) * (-1 * ζ) = -(⟨κ * e a, v⟩ : ℂ) by
      calc
        _ = -((⟨κ * e a, v⟩ : ℂ) * (conj ζ * ζ)) := by ring
        _ = _ := by rw [hn, mul_one]]
    rfl
  · simp only [trianglePoint, hi, hj, if_false, false_and, or_self, hξ]
    simp [Complex.mul_re]

private theorem trianglePoint_covariance (ζ : ℂ) (t : Fin 3 → ℂ)
    (hζ : ‖ζ‖ = 1) (ht : ∀ a, ‖t a‖ = 1) (a i j : Fin 3) :
    (trianglePoint ζ t a i * conj (trianglePoint ζ t a j)).re =
      if i = j then 1 else if a = i ∨ a = j then -ζ.re else 1 := by
  have ht1 : t a * conj (t a) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ht, one_pow]
    simp
  have hz1 : ζ * conj ζ = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ, one_pow]
    simp
  rw [trianglePoint, trianglePoint, map_mul]
  rw [show t a * (if a = i then ζ else -1) * (conj (t a) * conj (if a = j then ζ else -1)) =
    (if a = i then ζ else -1) * conj (if a = j then ζ else -1) by
    calc
      _ = (t a * conj (t a)) * ((if a = i then ζ else -1) *
          conj (if a = j then ζ else -1)) := by ring
      _ = _ := by rw [ht1, one_mul]]
  by_cases hij : i = j
  · subst j
    by_cases hi : a = i <;> simp [hi, hz1]
  · by_cases hi : a = i
    · have hj : a ≠ j := fun h => hij (hi.symm.trans h)
      simp [hij, hi, hj]
    · by_cases hj : a = j <;> simp [hi, hj, hij, Ne.symm hij]

/-- Bilinear and Hermitian moments of the unsymmetrized three-point rule,
after taking their real parts (equivalently, averaging conjugate partners). -/
theorem triangle_realMoments (ζ : ℂ) (t : Fin 3 → ℂ) (κ v : ℝ) (e w : Fin 3 → ℝ)
    (hζ : ‖ζ‖ = 1) (ht1 : ∀ a, ‖t a‖ = 1)
    (ht : ∀ a, (w a : ℂ) * t a ^ 2 = (⟨κ * e a, v⟩ : ℂ) * conj ζ)
    (hk : κ * (1 + ζ.re) = 1)
    (hdiag : κ * (∑ i, e i) * ζ.re + v * ζ.im = 1) :
    (∀ i j, ∑ a, w a * (trianglePoint ζ t a i * trianglePoint ζ t a j).re =
      triangleEntries e i j) ∧
    (∀ i j, ∑ a, w a * (trianglePoint ζ t a i * conj (trianglePoint ζ t a j)).re =
      if i = j then ∑ a, w a else (∑ a, w a) - (1 + ζ.re) * (w i + w j)) := by
  have hk' (a : Fin 3) : κ * (1 + ζ.re) * e a = e a := by rw [hk, one_mul]
  simp only [Fin.sum_univ_three] at hdiag
  constructor
  · intro i j
    simp only [trianglePoint_bilinear ζ t κ v e w hζ ht, triangleEntries, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) <;>
      nlinarith only [hdiag, hk' 0, hk' 1, hk' 2]
  · intro i j
    simp only [trianglePoint_covariance ζ t hζ ht1, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) <;> ring


/-- A closed formula for the mass of the complex triangle rule. -/
noncomputable def triangleWeight (κ v : ℝ) (e : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  ‖(⟨κ * e a, v⟩ : ℂ)‖

theorem triangleWeight_eq {κ : ℝ} (hκ : 0 < κ) (v : ℝ) (e : Fin 3 → ℝ) (a : Fin 3) :
    triangleWeight κ v e a = κ * Real.sqrt (e a ^ 2 + (v / κ) ^ 2) := by
  apply le_antisymm <;> apply nonneg_le_nonneg_of_sq_le_sq
  · exact mul_nonneg hκ.le (Real.sqrt_nonneg _)
  · rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (by positivity), triangleWeight,
      Complex.sq_norm, Complex.normSq_apply]
    rw [div_pow]
    field_simp [hκ.ne']
    ring_nf
    exact le_rfl
  · exact norm_nonneg _
  · rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt (by positivity), triangleWeight,
      Complex.sq_norm, Complex.normSq_apply]
    rw [div_pow]
    field_simp [hκ.ne']
    ring_nf
    exact le_rfl

/-- Construction of the six-atom triangle rule from a pair of angle/mass parameters. -/
theorem exists_triangleMeasure_complex (e : Fin 3 → ℝ) (κ v : ℝ) (ζ : ℂ)
    (hκ : 0 < κ) (he : ∀ i, 0 < e i) (hζ : ‖ζ‖ = 1) (hk : κ * (1 + ζ.re) = 1)
    (hdiag : κ * (∑ i, e i) * ζ.re + v * ζ.im = 1)
    (hM : ∑ a, triangleWeight κ v e a ≤ gamma) :
    ∃ μ : TriangleMeasure (Fin 3 × Bool) (triangleEntries e),
      μ.mass = ∑ a, triangleWeight κ v e a ∧
      ∀ i j, μ.mass * μ.covariance i j =
        if i = j then μ.mass
        else μ.mass - (1 + ζ.re) * (triangleWeight κ v e i + triangleWeight κ v e j) := by
  let ξ (a : Fin 3) : ℂ := ⟨κ * e a, v⟩
  let w := triangleWeight κ v e
  let M := ∑ a, w a
  have hw (a : Fin 3) : 0 < w a := by
    apply norm_pos_iff.mpr
    intro hz
    have hp := mul_pos hκ (he a)
    have h := congrArg Complex.re hz
    change κ * e a = 0 at h
    exact hp.ne' h
  have hroot (a : Fin 3) : ∃ b : ℂ, b ^ 2 = ξ a * conj ζ / w a :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  choose t ht using hroot
  have ht1 (a : Fin 3) : ‖t a‖ = 1 := by
    have h := congrArg norm (ht a)
    rw [norm_pow, norm_div, norm_mul, Complex.norm_conj, hζ, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw a)] at h
    change ‖t a‖ ^ 2 = w a / w a at h
    rw [div_self (hw a).ne'] at h
    nlinarith only [h, norm_nonneg (t a)]
  have ht' (a : Fin 3) : (w a : ℂ) * t a ^ 2 = ξ a * conj ζ := by
    rw [ht, mul_comm]
    apply div_mul_cancel₀
    exact_mod_cast (hw a).ne'
  obtain ⟨hB, hN⟩ := triangle_realMoments ζ t κ v e w hζ ht1 ht' hk hdiag
  have hp (a i : Fin 3) : ‖trianglePoint ζ t a i‖ = 1 := by
    rw [trianglePoint, norm_mul, ht1, one_mul]
    by_cases h : a = i <;> simp [h, hζ]
  have hMl : 1 ≤ M := by
    have hdiag' := hB 0 0
    rw [triangleEntries, if_pos rfl] at hdiag'
    rw [← hdiag']
    apply Finset.sum_le_sum
    intro a _
    have h := Complex.re_le_norm (trianglePoint ζ t a 0 * trianglePoint ζ t a 0)
    rw [norm_mul, hp, one_mul] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw a).le
  have hm : 0 < M := by linarith
  let μw (a : Fin 3 × Bool) : ℝ := (w a.1 / 2) / M
  let μz := conjugatePoint (trianglePoint ζ t)
  let N (i j : Fin 3) : ℝ :=
    (if i = j then M else M - (1 + ζ.re) * (w i + w j)) / M
  have hweightsum : ∑ a, μw a = 1 := by
    simp only [μw, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_lhs => arg 2; ext a; rw [← add_div, add_halves]
    rw [← Finset.sum_div, div_self hm.ne']

  have hweight (a : Fin 3 × Bool) :
      (M : ℂ) * (μw a : ℂ) = ((w a.1 / 2 : ℝ) : ℂ) := by
    have h : M * μw a = w a.1 / 2 := by
      dsimp only [μw]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
    exact_mod_cast h
  have hweighted (f : Fin 3 × Bool → ℂ) :
      (M : ℂ) * ∑ a, (μw a : ℂ) * f a = ∑ a, ((w a.1 / 2 : ℝ) : ℂ) * f a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_assoc, hweight]
  have hN' (i j : Fin 3) : M * N i j =
      if i = j then M else M - (1 + ζ.re) * (w i + w j) := by
    dsimp only [N]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
  refine ⟨⟨M, hMl, hM, μw, fun a => ?_, hweightsum,
    μz, fun a i => ?_, N, fun i j => ?_, fun i j => ?_⟩, rfl, hN'⟩
  · exact div_nonneg (div_nonneg (hw a.1).le (by norm_num)) hm.le
  · by_cases h : a.2 = true <;> simp [μz, conjugatePoint, hp, h]
  · rw [hweighted (fun a => μz a i * μz a j)]
    simp only [μz, pair_average_bilinear, hB]
  · apply mul_left_cancel₀ (show (M : ℂ) ≠ 0 by exact_mod_cast hm.ne')
    rw [hweighted (fun a => μz a i * conj (μz a j))]
    simp only [μz, pair_average_hermitian, hN, ← Complex.ofReal_mul, hN']
    rfl

end Tridisk.RealGraded
