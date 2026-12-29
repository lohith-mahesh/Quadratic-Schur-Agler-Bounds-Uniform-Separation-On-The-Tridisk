import Tridisk.RealGraded.TriangleMoments
import Tridisk.RealGraded.TriangleArithmetic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Selection of the triangle measure, and the covariance bound on the zero-sum plane. -/

namespace Tridisk.RealGraded

open Complex
open scoped ComplexConjugate

/-- The parameters of a real symmetric matrix with unit diagonal. -/
noncomputable def triangleParameters (C : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then (1 - C 0 1 - C 0 2 + C 1 2) / 2
  else if i = 1 then (1 - C 0 1 - C 1 2 + C 0 2) / 2
  else (1 - C 0 2 - C 1 2 + C 0 1) / 2

theorem triangleParameters_spec (C : Fin 3 → Fin 3 → ℝ)
    (hdiag : ∀ i, C i i = 1) (hsym : ∀ i j, C i j = C j i) :
    triangleEntries (triangleParameters C) = C := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp (config := { decide := true }) only [triangleEntries, triangleParameters,
      hdiag, if_pos, if_neg] <;>
      norm_num [Fin.ext_iff] <;>
      ring_nf
  all_goals first | rfl | exact (hsym _ _).symm

private def flipSign (i j : Fin 3) : ℝ := if i = j then -1 else 1

theorem exists_nonneg_triangleParameters (C : Fin 3 → Fin 3 → ℝ)
    (hdiag : ∀ i, C i i = 1) (hsym : ∀ i j, C i j = C j i)
    (hentry : ∀ i j, |C i j| ≤ 1) :
    ∃ e s : Fin 3 → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ i, |s i| = 1) ∧
      ∀ i j, C i j = s i * s j * triangleEntries e i j := by
  let e := triangleParameters C
  have heq : triangleEntries e = C := triangleParameters_spec C hdiag hsym
  have hpair (i j : Fin 3) (hij : i ≠ j) : 0 ≤ e i + e j ∧ e i + e j ≤ 2 := by
    have h := abs_le.mp (hentry i j)
    rw [← heq, triangleEntries, if_neg hij] at h
    constructor <;> linarith only [h.1, h.2]
  classical
  by_cases he : ∀ i, 0 ≤ e i
  · refine ⟨e, fun _ => 1, he, fun _ => abs_one, fun _ _ => ?_⟩
    rw [one_mul, one_mul, heq]
  push_neg at he
  obtain ⟨i, hi⟩ := he
  let E := ∑ j, e j
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  have hE : E = e 0 + e 1 + e 2 := Fin.sum_univ_three e
  fin_cases i
  · change e 0 < 0 at hi
    refine ⟨![2 - E, e 2, e 1], flipSign 0, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> linarith only [hi, hE, h01.1, h02.1, h12.2]
    · intro j; unfold flipSign; split <;> norm_num
    · intro j k
      rw [← heq]
      fin_cases j <;> fin_cases k <;>
        simp (config := { decide := true }) [triangleEntries, flipSign] <;> linarith only [hE]
  · change e 1 < 0 at hi
    refine ⟨![e 2, 2 - E, e 0], flipSign 1, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> linarith only [hi, hE, h01.1, h12.1, h02.2]
    · intro j; unfold flipSign; split <;> norm_num
    · intro j k
      rw [← heq]
      fin_cases j <;> fin_cases k <;>
        simp (config := { decide := true }) [triangleEntries, flipSign] <;> linarith only [hE]
  · change e 2 < 0 at hi
    refine ⟨![e 1, e 0, 2 - E], flipSign 2, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp <;> linarith only [hi, hE, h02.1, h12.1, h01.2]
    · intro j; unfold flipSign; split <;> norm_num
    · intro j k
      rw [← heq]
      fin_cases j <;> fin_cases k <;>
        simp (config := { decide := true }) [triangleEntries, flipSign] <;> linarith only [hE]

/-- The determinant identity controls the allowable positive parameters. -/
theorem triangle_det (e : Fin 3 → ℝ) :
    Matrix.det (triangleEntries e : Matrix (Fin 3) (Fin 3) ℝ) =
      2 * (e 0 * e 1 * e 2 - ((∑ i, e i) - 2) * (e 0 * e 1 + e 0 * e 2 + e 1 * e 2)) := by
  rw [Matrix.det_fin_three, Fin.sum_univ_three]
  simp (config := { decide := true }) [triangleEntries]
  ring

theorem triangle_large_parameters (e : Fin 3 → ℝ) (hE : 2 < ∑ i, e i)
    (hentry : ∀ i j, |triangleEntries e i j| ≤ 1)
    (hdet : 0 ≤ Matrix.det (triangleEntries e : Matrix (Fin 3) (Fin 3) ℝ)) :
    let y := (∑ i, e i) - 2
    (∀ i, y ≤ e i) ∧ (∑ i, 1 / e i ≤ 1 / y) ∧ y ≤ 1 / 4 := by
  dsimp
  let y := (∑ i, e i) - 2
  have hy : 0 < y := sub_pos.mpr hE
  have hpair (i j : Fin 3) (hij : i ≠ j) : e i + e j ≤ 2 := by
    have h := (abs_le.mp (hentry i j)).1
    rw [triangleEntries, if_neg hij] at h
    linarith
  have hy' : y = e 0 + e 1 + e 2 - 2 := by simp [y, Fin.sum_univ_three]
  have hle (i : Fin 3) : y ≤ e i := by
    have h01 := hpair 0 1 (by decide)
    have h02 := hpair 0 2 (by decide)
    have h12 := hpair 1 2 (by decide)
    fin_cases i
    · change y ≤ e 0; linarith only [hy', h12]
    · change y ≤ e 1; linarith only [hy', h02]
    · change y ≤ e 2; linarith only [hy', h01]
  have h0 : 0 < e 0 := hy.trans_le (hle 0)
  have h1 : 0 < e 1 := hy.trans_le (hle 1)
  have h2 : 0 < e 2 := hy.trans_le (hle 2)
  have hR : 1 / e 0 + 1 / e 1 + 1 / e 2 ≤ 1 / y := by
    have hfrac : 1 / e 0 + 1 / e 1 + 1 / e 2 =
        (e 0 * e 1 + e 0 * e 2 + e 1 * e 2) / (e 0 * e 1 * e 2) := by
      field_simp [h0.ne', h1.ne', h2.ne']
      ring
    rw [hfrac]
    apply (div_le_div_iff₀ (by positivity) hy).2
    rw [triangle_det] at hdet
    change 0 ≤ 2 * (e 0 * e 1 * e 2 - y * (e 0*e 1 + e 0*e 2 + e 1*e 2)) at hdet
    nlinarith only [hdet]
  refine ⟨hle, ?_, ?_⟩
  · rwa [Fin.sum_univ_three]
  · have hcoord := triangle_coordinate_bound h0 h1 h2 hy
      (show e 0 + e 1 + e 2 = 2 + y by linarith [hy']) hR
    change y ≤ 1 / 4
    have hrad : 0 ≤ 1 - 4 * y := (sq_nonneg _).trans hcoord
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      (by simpa only [mul_comm y] using sub_nonneg.mp hrad)

/-- A compact convex combination of the all-equal and the one-flip signs. -/
theorem exists_triangleMeasure_sign (e : Fin 3 → ℝ)
    (he : ∀ i, 0 ≤ e i) (hE : ∑ i, e i ≤ 2) :
    ∃ μ : TriangleMeasure (Fin 3 ⊕ Unit) (triangleEntries e),
      μ.mass = 1 ∧ μ.covariance = triangleEntries e := by
  let w : Fin 3 ⊕ Unit → ℝ := Sum.elim (fun i => e i / 2) (fun _ => 1 - (∑ i, e i) / 2)
  let z : Fin 3 ⊕ Unit → Fin 3 → ℂ := Sum.elim (fun i j => flipSign i j) (fun _ _ => 1)
  have hw (a : Fin 3 ⊕ Unit) : 0 ≤ w a := by
    cases a with
    | inl i => exact div_nonneg (he i) (by norm_num)
    | inr u => dsimp [w]; linarith
  have hz (a : Fin 3 ⊕ Unit) (i : Fin 3) : ‖z a i‖ = 1 := by
    cases a with
    | inl a => by_cases h : a = i <;> simp [z, flipSign, h]
    | inr a => simp [z]
  have hconj (a : Fin 3 ⊕ Unit) (i : Fin 3) : conj (z a i) = z a i := by
    cases a <;> simp [z]
  have hsum : ∑ a, w a = 1 := by
    simp only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      ← Finset.sum_div]
    ring
  have hB (i j : Fin 3) :
      ∑ a, (w a : ℂ) * (z a i * z a j) = (triangleEntries e i j : ℂ) := by
    simp only [Fintype.sum_sum_type, z, w, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp (config := { decide := true }) [flipSign, triangleEntries] <;> ring
  refine ⟨⟨1, le_rfl, by linarith [gamma_bounds.1], w, hw, hsum, z, hz,
    triangleEntries e, ?_, ?_⟩, rfl, rfl⟩
  · intro i j; simpa using hB i j
  · intro i j; simpa only [hconj] using hB i j

/-- The rule for the first positive triangle regime preserves the quadratic
form of the covariance on the zero-sum plane. -/
theorem exists_triangleMeasure_small (e : Fin 3 → ℝ) (he : ∀ i, 0 < e i)
    (hEl : 2 < ∑ i, e i) (hEu : ∑ i, e i ≤ 11 / 5) :
    ∃ μ : TriangleMeasure (Fin 3 × Bool) (triangleEntries e),
      ∀ i j, μ.mass * μ.covariance i j = triangleEntries e i j + (μ.mass - 1) := by
  let E := ∑ i, e i
  let c := 1 / (E - 1)
  let κ := (E - 1) / E
  let ζ : ℂ := ⟨c, Real.sqrt (1 - c ^ 2)⟩
  have hE : 2 < E := hEl
  have hE0 : 0 < E := by linarith
  have hE1 : 0 < E - 1 := by linarith
  have hc : 0 < c := one_div_pos.mpr hE1
  have hc' : c ≤ 1 := (div_le_one hE1).2 (by linarith)
  have hκ : 0 < κ := div_pos hE1 hE0
  have hζ : ‖ζ‖ = 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith only [hc.le, hc'])
    have h : ‖ζ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change c * c + Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1
      nlinarith only [hs]
    nlinarith only [h, norm_nonneg ζ]
  have hk : κ * (1 + ζ.re) = 1 := by
    change (E - 1) / E * (1 + 1 / (E - 1)) = 1
    field_simp [hE0.ne', hE1.ne']
  have hkc : κ * E * ζ.re + 0 * ζ.im = 1 := by
    change (E - 1) / E * E * (1 / (E - 1)) + 0 * ζ.im = 1
    field_simp [hE0.ne', hE1.ne']
  have hw (a : Fin 3) : triangleWeight κ 0 e a = κ * e a := by
    rw [triangleWeight_eq hκ, zero_div, zero_pow (by decide), add_zero, Real.sqrt_sq (he a).le]
  have hmass : ∑ a, triangleWeight κ 0 e a = E - 1 := by
    simp only [hw, ← Finset.mul_sum]
    change ((E - 1) / E) * E = E - 1
    exact div_mul_cancel₀ _ hE0.ne'
  obtain ⟨μ, hM, hN⟩ := exists_triangleMeasure_complex e κ 0 ζ hκ he hζ hk hkc
    (hmass ▸ (triangle_mass_small hEl hEu).2)
  refine ⟨μ, fun i j => ?_⟩
  rw [hN, triangleEntries]
  by_cases h : i = j
  · simp [h]
  · simp only [h, if_false, hw]
    calc
      _ = μ.mass - (κ * (1 + ζ.re)) * (e i + e j) := by ring
      _ = _ := by rw [hk]; ring

/-- The rule in the final positive regime and its diagonal covariance error. -/
theorem exists_triangleMeasure_large (e : Fin 3 → ℝ) {y : ℝ}
    (hy : 1 / 5 ≤ y) (hY : y ≤ 1 / 4) (he : ∀ i, y ≤ e i)
    (hE : ∑ i, e i = 2 + y) (hR : ∑ i, 1 / e i ≤ 1 / y) :
    ∃ μ : TriangleMeasure (Fin 3 × Bool) (triangleEntries e), ∃ ε : Fin 3 → ℝ,
      (∀ i, 0 ≤ ε i ∧ ε i < 1 / 28) ∧
      ∀ i j, μ.mass * μ.covariance i j =
        if i = j then μ.mass else μ.mass - (e i + ε i + (e j + ε j)) := by
  let L := triangleL
  let κ := triangleKappa
  let u := triangleShift y
  let v := κ * u
  let ζ : ℂ := ⟨(L - 1) / (L + 1), 2 * Real.sqrt L / (L + 1)⟩
  have hL : 0 < L := triangleL_pos
  have hL1 : 0 < L + 1 := by positivity
  have hSL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hκ : 0 < κ := triangleKappa_pos
  have he' (i : Fin 3) : 0 < e i := by linarith only [hy, he i]
  have hζ : ‖ζ‖ = 1 := by
    have h : ‖ζ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [ζ]
      field_simp [hL1.ne']
      nlinarith only [Real.sq_sqrt hL.le]
    nlinarith only [h, norm_nonneg ζ]
  have hk : κ * (1 + ζ.re) = 1 := by
    change (L + 1) / (2 * L) * (1 + (L - 1) / (L + 1)) = 1
    field_simp [hL.ne', hL1.ne']
    ring
  have hdiag : κ * (∑ i, e i) * ζ.re + v * ζ.im = 1 := by
    rw [hE]
    change (L + 1) / (2 * L) * (2 + y) * ((L - 1) / (L + 1)) +
      ((L + 1) / (2 * L) * ((2 - (L - 1) * y) / (2 * Real.sqrt L))) *
        (2 * Real.sqrt L / (L + 1)) = 1
    field_simp [hL.ne', hL1.ne', hSL.ne']
    ring
  have hw (a : Fin 3) : triangleWeight κ v e a = κ * Real.sqrt (e a ^ 2 + u ^ 2) := by
    rw [triangleWeight_eq hκ]
    change κ * Real.sqrt (e a ^ 2 + (κ * u / κ) ^ 2) = _
    rw [mul_div_cancel_left₀ u hκ.ne']
  have hmass : ∑ a, triangleWeight κ v e a ≤ gamma := by
    simpa only [hw, ← Finset.mul_sum] using triangle_mass_large e hy hY he' hE hR
  obtain ⟨μ, _, hN⟩ := exists_triangleMeasure_complex e κ v ζ hκ he' hζ hk hdiag hmass
  let ε (i : Fin 3) := Real.sqrt (e i ^ 2 + u ^ 2) - e i
  refine ⟨μ, ε, fun i => triangle_point_error (hy.trans (he i)) (triangle_shift_abs hy hY), ?_⟩
  intro i j
  rw [hN]
  by_cases h : i = j
  · simp [h]
  · simp only [h, if_false, hw, ε]
    calc
      _ = μ.mass - (κ * (1 + ζ.re)) *
          (Real.sqrt (e i ^ 2 + u ^ 2) + Real.sqrt (e j ^ 2 + u ^ 2)) := by ring
      _ = _ := by rw [hk]; ring

end Tridisk.RealGraded
