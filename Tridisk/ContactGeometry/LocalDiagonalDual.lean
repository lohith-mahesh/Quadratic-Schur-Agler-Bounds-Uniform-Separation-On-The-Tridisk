import Tridisk.Foundations.RealGramWeakDual
import Mathlib.Data.Matrix.Block

/-! A diagonal dual certificate near the real equilateral contact kernel.
The coefficient of the constant-direction Gram loss is 1-B: the
equilateral matrix is mI-J, with J the all-ones matrix. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped Matrix ENNReal

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def centeredContactMatrix (m B χ : ℝ) (b : Fin 3 → ℝ) : M :=
  fun i j => (if i = j then m + (χ+2)*b i else 0) - (1-B) - b i - b j

private theorem real_psd_of_symmetric_form (A : M)
    (hs : ∀ i j, A j i = A i j)
    (h : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef := by
  refine ⟨?_, fun x => by simpa only [star_trivial] using h x⟩
  ext i j
  simpa only [Matrix.conjTranspose_apply, star_trivial] using hs i j

private theorem two_blocks_psd {A B : M} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian, hB.isHermitian]
    simp
  · intro x
    have h₁ := hA.2 (x ∘ Sum.inl)
    have h₂ := hB.2 (x ∘ Sum.inr)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      using add_nonneg h₁ h₂

private theorem diagonal_dual_real (A : M) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : (Matrix.diagonal w-A).PosSemidef)
    (hp : (Matrix.diagonal w+A).PosSemidef) :
    schurAglerNorm (quadraticPolynomial fun i j => (A i j : ℂ)) ≤ ENNReal.ofReal (∑ i, w i) := by
  apply schurAglerNorm_le_of_diagonal_certificate _ w hw
  have he : repeatedDiagonal w - quadraticBlock (fun i j => (A i j : ℂ)) =
      Matrix.fromBlocks (Matrix.diagonal w-A) 0 0 (Matrix.diagonal w+A) := by
    ext i j
    cases i <;> cases j <;>
      simp [repeatedDiagonal, quadraticBlock, Matrix.diagonal_apply, sub_eq_add_neg]
  rw [he]
  exact two_blocks_psd hm hp

private theorem plus_budget {e L C u v p : ℝ} (he : 0 ≤ e) (hL : (17/5 : ℝ)*e ≤ L)
    (hC : C ≤ ((1001/1000 : ℝ)*3)*e) (hu : u ≤ (1/1000 : ℝ)*e) (hv : v ≤ 3*e)
    (hp : p ≤ 10*u+v/10) : 0 ≤ L-C-p := by
  linarith only [he, hL, hC, hu, hv, hp]

/-- With centered mixed coefficients, the local quadratic is bounded by a
diagonal certificate of mass 3m + 3v/(1-B). Neither a rank reduction nor a
separate sign case is needed. -/
theorem centered_contact_operator_bound {m B χ : ℝ} (b : Fin 3 → ℝ)
    (hm : (7/4 : ℝ) ≤ m) (hB : |B| ≤ 1/1000) (hχ : |χ| ≤ 23)
    (hb : ∀ i, |b i| ≤ 1/1000) (hv₀ : ∑ i, b i^2 ≤ (1/1000 : ℝ)) (hs : ∑ i, b i = 0) :
    schurAglerNorm (quadraticPolynomial fun i j => (centeredContactMatrix m B χ b i j : ℂ)) ≤
      ENNReal.ofReal (3*m + 3*(∑ i, b i^2)/(1-B)) := by
  classical
  let c := 1-B
  let v := ∑ i, b i^2
  let t := v/c
  let w : Fin 3 → ℝ := fun i => m+(χ+2)*b i+t
  let A := centeredContactMatrix m B χ b
  have hc : 0 < c := by have hh := abs_le.mp hB; dsimp [c]; linarith
  have hc' : c ≤ 1001/1000 := by have hh := abs_le.mp hB; dsimp [c]; linarith
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ t := div_nonneg hv hc.le
  have hχ' : |χ+2| ≤ 25 := (abs_add_le χ 2).trans (by norm_num; linarith)
  have hprod (i : Fin 3) : |(χ+2)*b i| ≤ (1/40 : ℝ) := by
    rw [abs_mul]
    have h := mul_le_mul hχ' (hb i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 25)
    norm_num at h ⊢
    exact h
  have hw (i : Fin 3) : 0 ≤ w i := by
    have h := (abs_le.mp (hprod i)).1
    dsimp [w]
    linarith only [h, hm, ht]
  have hsymm (i j : Fin 3) : A i j = A j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [A, centeredContactMatrix, h, Ne.symm h]; ring
  have hcauchy₁ (x : Fin 3 → ℝ) : (∑ i, b i*x i)^2 ≤ v * (∑ i, (x i)^2) := by
    exact sum_mul_sq_le_sq_mul_sq univ b x
  have hcauchy₂ (x : Fin 3 → ℝ) : (∑ i, x i)^2 ≤ 3 * ∑ i, (x i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 => (1 : ℝ)) x
  have hminus : (Matrix.diagonal w-A).PosSemidef := by
    apply real_psd_of_symmetric_form
    · intro i j
      by_cases h : i = j
      · subst j; rfl
      · simp [Matrix.diagonal_apply, h, Ne.symm h, hsymm i j]
    · intro x
      let u := ∑ i, b i*x i
      let s := ∑ i, x i
      let e := ∑ i, (x i)^2
      have hex : x ⬝ᵥ ((Matrix.diagonal w-A) *ᵥ x) = t*e+c*s^2+2*u*s := by
        simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_three,
          w, A, centeredContactMatrix, c, u, s, e]
        ring
      have hu : u^2/c ≤ t*e := by
        have h := div_le_div_of_nonneg_right (hcauchy₁ x) hc.le
        change u^2 / c ≤ (v*e)/c at h
        convert h using 1
        dsimp [t]
        ring
      rw [hex, show t*e+c*s^2+2*u*s = c*(s+u/c)^2 + (t*e-u^2/c) by field_simp [hc.ne']; ring]
      exact add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sub_nonneg.mpr hu)
  have hplus : (Matrix.diagonal w+A).PosSemidef := by
    apply real_psd_of_symmetric_form
    · intro i j
      by_cases h : i = j
      · subst j; rfl
      · simp [Matrix.diagonal_apply, h, Ne.symm h, hsymm i j]
    · intro x
      let u := ∑ i, b i*x i
      let s := ∑ i, x i
      let e := ∑ i, (x i)^2
      have he : 0 ≤ e := sum_nonneg fun _ _ => sq_nonneg _
      have hex : x ⬝ᵥ ((Matrix.diagonal w+A) *ᵥ x) =
          (∑ i, (2*m+2*(χ+2)*b i+t)*(x i)^2)-c*s^2-2*u*s := by
        simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_three,
          w, A, centeredContactMatrix, c, u, s]
        ring
      have hlin : (17/5 : ℝ)*e ≤ ∑ i, (2*m+2*(χ+2)*b i+t)*(x i)^2 := by
        unfold e
        rw [mul_sum]
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h := (abs_le.mp (hprod i)).1
        linarith only [h, hm, ht]
      have hu : u^2 ≤ (1/1000 : ℝ)*e := (hcauchy₁ x).trans (mul_le_mul_of_nonneg_right hv₀ he)
      have hsv : c*s^2 ≤ ((1001/1000 : ℝ)*3)*e := by
        calc
          c*s^2 ≤ (1001/1000 : ℝ)*s^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg s)
          _ ≤ (1001/1000 : ℝ)*(3*e) := mul_le_mul_of_nonneg_left (hcauchy₂ x) (by norm_num)
          _ = _ := by ring
      have hv' : s^2 ≤ 3*e := hcauchy₂ x
      have hx : 2*u*s ≤ 10*u^2+s^2/10 := by nlinarith only [sq_nonneg (10*u-s)]
      rw [hex]
      exact plus_budget he hlin hsv hu hv' hx
  refine (diagonal_dual_real A w hw hminus hplus).trans ?_
  apply ENNReal.ofReal_le_ofReal
  dsimp [w, t, c, v]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hs, mul_zero, add_zero]
  ring_nf
  exact le_rfl

end Tridisk.ContactGeometry
