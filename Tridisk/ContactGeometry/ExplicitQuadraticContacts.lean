import Tridisk.ContactGeometry.ExplicitContactConditioning
import Tridisk.ContactGeometry.LocalScalarChart
import Tridisk.ContactGeometry.LocalChartDistance
import Tridisk.ContactGeometry.ExplicitLinearConditioning

/-! Exact even and odd quadratic tests on the two conjugate triples. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial
open scoped ENNReal

noncomputable def chartSquares (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 4,a 5,a 6]
noncomputable def chartMixedRe (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 9/2,a 8/2,a 7/2]
noncomputable def chartMixedIm (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 16/2,a 15/2,a 14/2]

noncomputable def pairedQuadraticTest (a : Fin 17 → ℝ) (e : Bool) (i : Fin 3) : ℝ :=
  (star (eval (orbitPoint i e).val equilateralPolynomial) *
    eval (orbitPoint i e).val (chartQuadratic a)).re/equilateralSize

theorem paired_quadratic_test_sum (a : Fin 17 → ℝ) (hg : (modelChartValue a).re = 0) :
    (∑ i, pairedQuadraticTest a false i)+(∑ i, pairedQuadraticTest a true i) = 0 := by
  have h := gauge_orbit_sum_zero a hg
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_bool] at h
  unfold pairedQuadraticTest
  simp only [← sum_div, ← add_div]
  rw [add_comm, h, zero_div]

private theorem chart_eval_single (a : Fin 17 → ℝ) (w : ℂ) (i : Fin 3) :
    eval (singleExceptional w i) (chartQuadratic a) =
      realForm (chartSquares a) (chartMixedRe a) (singleExceptional w i) +
      Complex.I * realForm (fun _ => 0) (chartMixedIm a) (singleExceptional w i) := by
  fin_cases i <;> simp [chartQuadratic,chartCoefficient,realForm,singleExceptional,
    chartSquares,chartMixedRe,chartMixedIm] <;> ring

private theorem realForm_extract_mean (A B : Fin 3 → ℝ) (w : ℂ) (i : Fin 3) :
    realForm A B (singleExceptional w i) =
      (squareMean A : ℂ)*(2+w^2)+(squareMean B : ℂ)*(2*(1+2*w)) +
      ((A i-squareMean A : ℝ) : ℂ)*(w^2-1) +
      ((B i-squareMean B : ℝ) : ℂ)*(2*(1-w)) := by
  fin_cases i <;> simp [realForm,singleExceptional,squareMean] <;> ring

private theorem orbitPoint_single (i : Fin 3) (e : Bool) :
    (orbitPoint i e).val = singleExceptional (orbitPhase e) i := by
  funext j
  by_cases h : i=j
  · subst j
    simp [orbitPoint,singleExceptional]
  · simp [orbitPoint,singleExceptional,h,Ne.symm h]

private theorem equilateral_eval_single (w : ℂ) (i : Fin 3) :
    eval (singleExceptional w i) equilateralPolynomial =
      equilateralContactValue (Real.sqrt 13) w := by
  rw [← realForm_equilateral (Real.sqrt 13) w i]
  fin_cases i <;> simp [equilateralPolynomial,eval_symmetricCoefficients,
    symmetricQuadratic, realForm, singleExceptional, alpha] <;> ring

private theorem realForm_star (A B : Fin 3 → ℝ) (w : ℂ) (j : Fin 3) :
    realForm A B (singleExceptional (star w) j) =
      star (realForm A B (singleExceptional w j)) := by
  fin_cases j <;> simp [realForm,singleExceptional,Complex.star_def,map_add,map_mul,map_pow]

private theorem equilateralContactValue_star (w : ℂ) :
    equilateralContactValue (Real.sqrt 13) (star w) =
      star (equilateralContactValue (Real.sqrt 13) w) := by
  simp [equilateralContactValue, Complex.star_def, map_add,map_sub,map_mul,map_pow]

theorem paired_quadratic_test_formulas (a : Fin 17 → ℝ) :
    let w := equilateralPhase
    let Q := equilateralContactValue (Real.sqrt 13) w
    let S := equilateralSize
    let κ := (star Q*(w^2-1)).re/S
    let ξ := (star Q*(2*(1-w))).re/S
    let μ := (star Q*(2+w^2)).re/S
    let ζ₀ := (star Q*(2*(1+2*w))).im/S
    let ζ₁ := (star Q*(2*(1-w))).im/S
    let A := chartSquares a
    let B := chartMixedRe a
    let J := chartMixedIm a
    let p := pairedMean (pairedQuadraticTest a false) (pairedQuadraticTest a true)
    let d := pairedDifference (pairedQuadraticTest a false) (pairedQuadraticTest a true)
    (∀ i, p i = μ*(squareMean A-squareMean B)+κ*(A i-squareMean A)+ξ*(B i-squareMean B)) ∧
      (∀ i, d i = -ζ₀*squareMean J-ζ₁*(J i-squareMean J)) := by
  dsimp only
  let w := equilateralPhase
  let Q := equilateralContactValue (Real.sqrt 13) w
  let A := chartSquares a
  let B := chartMixedRe a
  let J := chartMixedIm a
  have hMean : (star Q*(2*(1+2*w))).re = -(star Q*(2+w^2)).re := by
    obtain ⟨b,hb,hw⟩ := explicit_orbitPhase_form false
    change w = exceptionalPoint (Real.sqrt 13) b at hw
    have H := (equilateral_circle_identities (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)) hb).1
    rw [← hw] at H
    change (star Q*(w+2)^2).re = 0 at H
    rw [show (w+2)^2 = (2+w^2)+2*(1+2*w) by ring,mul_add,Complex.add_re] at H
    linarith only [H]
  have hP (i : Fin 3) :
      pairedQuadraticTest a false i =
        ((star Q*realForm A B (singleExceptional w i)).re -
         (star Q*realForm (fun _ => 0) J (singleExceptional w i)).im)/equilateralSize := by
    unfold pairedQuadraticTest
    rw [orbitPoint_single,equilateral_eval_single,chart_eval_single]
    change (star Q * (realForm A B (singleExceptional w i)+
      Complex.I*realForm (fun _ => 0) J (singleExceptional w i))).re/_ = _
    congr 1
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]; ring
  have hN (i : Fin 3) :
      pairedQuadraticTest a true i =
        ((star Q*realForm A B (singleExceptional w i)).re +
         (star Q*realForm (fun _ => 0) J (singleExceptional w i)).im)/equilateralSize := by
    unfold pairedQuadraticTest
    rw [orbitPoint_single,equilateral_eval_single,chart_eval_single]
    change (star (equilateralContactValue (Real.sqrt 13) (star w)) *
      (realForm A B (singleExceptional (star w) i)+
        Complex.I*realForm (fun _ => 0) J (singleExceptional (star w) i))).re/_ = _
    rw [equilateralContactValue_star, star_star, realForm_star,realForm_star]
    congr 1
    simp [Q,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]; ring
  constructor
  · intro i
    unfold pairedMean
    rw [hP,hN,realForm_extract_mean A B]
    simp only [show ∀ (x y : ℂ), (star Q*(x+y)).re = (star Q*x).re+(star Q*y).re from
      fun x y => by rw [mul_add,Complex.add_re]]
    simp only [show ∀ (x : ℝ) (z : ℂ), (star Q*((x : ℂ)*z)).re = x*(star Q*z).re from
      fun x z => by rw [show star Q*((x : ℂ)*z) = (x : ℂ)*(star Q*z) by ring]; simp [Complex.mul_re]]
    rw [hMean]
    ring
  · intro i
    unfold pairedDifference
    rw [hP,hN,realForm_extract_mean (fun _ => 0) J]
    simp only [squareMean,zero_add,zero_div,Complex.ofReal_zero,zero_mul,sub_self,mul_zero,
      add_zero,show ∀ (x y : ℂ), (star Q*(x+y)).im = (star Q*x).im+(star Q*y).im from
        fun x y => by rw [mul_add,Complex.add_im]]
    simp only [show ∀ (x : ℝ) (z : ℂ), (star Q*((x : ℂ)*z)).im = x*(star Q*z).im from
      fun x z => by rw [show star Q*((x : ℂ)*z) = (x : ℂ)*(star Q*z) by ring]; simp [Complex.mul_im]]
    ring

/-- The actual real-square chart splits into the contact kernel,
centered square correction, and an imaginary mixed correction. -/
theorem explicit_quadratic_contact_decomposition (a : Fin 17 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hg : (modelChartValue a).re = 0)
    (hx : ∀ i, pairedQuadraticTest a false i ≤ δ)
    (hy : ∀ i, pairedQuadraticTest a true i ≤ δ) :
    ∃ k e : Fin 3 → ℝ,
      (∀ i, chartSquares a i = k i+e i) ∧
      chartMixedRe a = kernelMixed (Real.sqrt 13) k ∧
      (∑ i, e i) = 0 ∧
      Real.sqrt (∑ i, (e i)^2) ≤ 16*δ ∧
      Real.sqrt (4*(∑ i, (chartMixedIm a i)^2)) ≤ 6*δ ∧
      Real.sqrt ((∑ i, (e i)^2)+4*(∑ i, (chartMixedIm a i)^2)) ≤ (33/2)*δ := by
  let w := equilateralPhase
  let Q := equilateralContactValue (Real.sqrt 13) w
  let S := equilateralSize
  let r := Real.sqrt 13
  let κ := (star Q*(w^2-1)).re/S
  let ξ := (star Q*(2*(1-w))).re/S
  let μ := (star Q*(2+w^2)).re/S
  let ζ₀ := (star Q*(2*(1+2*w))).im/S
  let ζ₁ := (star Q*(2*(1-w))).im/S
  let A := chartSquares a
  let B := chartMixedRe a
  let J := chartMixedIm a
  let x := pairedQuadraticTest a false
  let y := pairedQuadraticTest a true
  let p := pairedMean x y
  let d := pairedDifference x y
  let E := fun i => p i/κ
  let I := fun i => -(squareMean d)/ζ₀-(d i-squareMean d)/ζ₁
  let K := fun i => A i-E i
  have hsum : (∑ i, x i)+(∑ i, y i) = 0 := paired_quadratic_test_sum a hg
  obtain ⟨b,hb,hw⟩ := explicit_orbitPhase_form false
  change w = exceptionalPoint r b at hw
  have hb₀ : 0 ≤ b := by
    have h := congrArg Complex.im hw
    change Real.sqrt (1 - ((r-7)/4)^2) = b at h
    exact h ▸ Real.sqrt_nonneg _
  have hBounds := explicit_conditioning_contacts b hb hb₀
  dsimp only at hBounds
  rw [← hw] at hBounds
  have hBounds' : (4/25 : ℝ) ≤ κ ∧ (69/100 : ℝ) ≤ ζ₀ ∧ (8/5 : ℝ) ≤ ζ₁ := hBounds
  obtain ⟨hκ,hζ₀,hζ₁⟩ := hBounds'
  have hv := equilateral_circle_identities (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)) hb
  dsimp only at hv
  rw [← hw] at hv
  have hκv : (star Q*(w^2-1)).re = (25*r-86)/6 := hv.2.1
  have hξv : (star Q*(2*(1-w))).re = (29+17*r)/6 := hv.2.2
  have hζ : ξ ≠ 0 := by
    change (star Q*(2*(1-w))).re/equilateralSize ≠ 0
    rw [hξv]
    exact (div_pos (by positivity) equilateralSize_pos).ne'
  have hμ : μ ≠ 0 := by
    have hQr : Q.re = (r+16)/6 := by
      dsimp [Q]
      rw [hw, contact_value_components (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)) hb]
    have hnum : (star Q*(2+w^2)).re = 3*Q.re + (star Q*(w^2-1)).re := by
      rw [show (2+w^2 : ℂ) = 3+(w^2-1) by ring,mul_add,Complex.add_re]
      simp [Complex.mul_re]; ring
    change (star Q*(2+w^2)).re/equilateralSize ≠ 0
    rw [hnum,hQr,hκv]
    exact (div_pos (by linarith only [sqrtThirteen_bounds.1]) equilateralSize_pos).ne'
  have hKappa : κ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hκ)
  have hZeta0 : ζ₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hζ₀)
  have hZeta1 : ζ₁ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hζ₁)
  have hC := paired_contact_conditioning hδ hx hy hsum hκ hζ₀ hζ₁
  change (∑ i,E i)=0 ∧ Real.sqrt (∑ i,(E i)^2) ≤ 16*δ ∧
    Real.sqrt (4*(∑ i,(I i)^2)) ≤ 6*δ ∧
    Real.sqrt ((∑ i,(E i)^2)+4*(∑ i,(I i)^2)) ≤ (33/2)*δ at hC
  obtain ⟨hEzero,hE,hI,hEI⟩ := hC
  have hPzero := (paired_contact_simplex hδ hx hy hsum).1
  have hF := paired_quadratic_test_formulas a
  change (∀ i, p i = μ*(squareMean A-squareMean B)+κ*(A i-squareMean A)+ξ*(B i-squareMean B)) ∧
    (∀ i, d i = -ζ₀*squareMean J-ζ₁*(J i-squareMean J)) at hF
  have hIK := paired_contact_inverse A B J p d κ ξ μ ζ₀ ζ₁ hKappa hμ hZeta0 hZeta1
    hPzero hF.1 hF.2
  change squareMean K = squareMean B ∧
    (∀ i, ξ*(B i-squareMean B) = -κ*(K i-squareMean K)) ∧ I = J at hIK
  have hratio : -κ/ξ = contactSlope r := by
    change -((star Q*(w^2-1)).re/equilateralSize)/((star Q*(2*(1-w))).re/equilateralSize) =
      -(25*r-86)/(29+17*r)
    rw [hκv,hξv]
    field_simp [equilateralSize_pos.ne',show (29+17*r : ℝ) ≠ 0 by positivity]
  have hBK : B = kernelMixed r K := by
    funext i
    have hu : B i-squareMean B = (-κ*(K i-squareMean K))/ξ :=
      (eq_div_iff hζ).2 (by simpa only [mul_comm] using hIK.2.1 i)
    unfold kernelMixed
    rw [← hIK.1] at hu
    calc
      B i = squareMean K+(-κ*(K i-squareMean K))/ξ := by linarith only [hIK.2.1 i,hu]
      _ = _ := by rw [← hratio]; ring
  rw [hIK.2.2] at hI hEI
  exact ⟨K,E,fun i => by dsimp [K]; ring,hBK,hEzero,hE,hI,hEI⟩

/-- Sharp decomposition using the actual scalar excess, not an assumed
bound on the test values. -/
theorem explicit_contact_conditioning_from_scalar (a : Fin 17 → ℝ)
    (hg : (modelChartValue a).re = 0) :
    let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
    ∃ k e : Fin 3 → ℝ,
      (∀ i, chartSquares a i = k i+e i) ∧
      chartMixedRe a = kernelMixed (Real.sqrt 13) k ∧
      (∑ i, e i) = 0 ∧
      Real.sqrt (∑ i, (e i)^2) ≤ 16*δ ∧
      Real.sqrt (4*(∑ i, (chartMixedIm a i)^2)) ≤ 6*δ ∧
      Real.sqrt ((∑ i, (e i)^2)+4*(∑ i, (chartMixedIm a i)^2)) ≤ (33/2)*δ := by
  let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
  have hs := local_chart_lower hg
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith only [hs,norm_nonneg (chartCoefficient a 0)]
  have h (e : Bool) (i : Fin 3) : pairedQuadraticTest a e i ≤ δ := by
    unfold pairedQuadraticTest
    apply (div_le_iff₀ equilateralSize_pos).2
    simpa only [mul_comm equilateralSize] using explicit_quadratic_contact_probe a i e
  exact explicit_quadratic_contact_decomposition a hδ hg (h false) (h true)

theorem explicit_remainder_energy (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (ha : ∀ i, chartSquares a i = k i+e i)
    (hb : chartMixedRe a = kernelMixed (Real.sqrt 13) k) :
    (chartDistance (a-chartVector (Real.sqrt 13) k))^2 =
      ‖chartCoefficient a 0‖^2 +
      (∑ i : Fin 3, ‖![chartCoefficient a 1,chartCoefficient a 2,chartCoefficient a 3] i‖^2) +
      (∑ i, (e i)^2)+4*(∑ i, (chartMixedIm a i)^2) := by
  have hA0 := ha 0
  have hA1 := ha 1
  have hA2 := ha 2
  have hB0 := congrFun hb 0
  have hB1 := congrFun hb 1
  have hB2 := congrFun hb 2
  simp [chartSquares,chartMixedRe] at hA0 hA1 hA2 hB0 hB1 hB2
  unfold chartDistance
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_succ, chartVector, chartCoefficient, chartMixedIm, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    hA0,hA1,hA2,← hB0,← hB1,← hB2]
  ring

/-- Combine the constant, linear, and quadratic correction energies.
This is the ordinary monomial coefficient norm used by the collar. -/
theorem explicit_contact_remainder (a : Fin 17 → ℝ) (hg : (modelChartValue a).re = 0) :
    let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
    ∃ k e : Fin 3 → ℝ, (∀ i, chartSquares a i = k i+e i) ∧
      chartMixedRe a = kernelMixed (Real.sqrt 13) k ∧
      (∑ i, e i) = 0 ∧
      Real.sqrt (∑ i, (e i)^2) ≤ 16*δ ∧
      Real.sqrt (4*(∑ i, (chartMixedIm a i)^2)) ≤ 6*δ ∧
      chartDistance (a-chartVector (Real.sqrt 13) k) ≤ (88/5)*δ := by
  let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
  have hSc := local_chart_lower hg
  have hC : ‖chartCoefficient a 0‖ ≤ δ := by dsimp [δ]; linarith only [hSc]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hC
  obtain ⟨k,e,hA,hB,hZ,hR,hI,hE⟩ := explicit_contact_conditioning_from_scalar a hg
  let L : Fin 3 → ℂ := ![chartCoefficient a 1,chartCoefficient a 2,chartCoefficient a 3]
  have hL : Real.sqrt (∑ i, ‖L i‖^2) ≤ (25/6)*δ := by
    have h := explicit_linear_conditioning_strong a hg
    change (6/25 : ℝ) * Real.sqrt (∑ i, ‖L i‖^2) ≤ δ at h
    linarith only [h]
  have hC₂ := (sq_le_sq₀ (norm_nonneg _) hδ).2 hC
  have hL₂ := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hL
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hL₂
  change Real.sqrt ((∑ i, (e i)^2)+4*(∑ i, (chartMixedIm a i)^2)) ≤ (33/2)*δ at hE
  have hE₂ := (sq_le_sq₀ (Real.sqrt_nonneg _) (by change 0 ≤ (33/2:ℝ)*δ; positivity)).2 hE
  rw [Real.sq_sqrt (by positivity)] at hE₂
  refine ⟨k,e,hA,hB,hZ,hR,hI,?_⟩
  change chartDistance (a-chartVector (Real.sqrt 13) k) ≤ (88/5)*δ
  apply (sq_le_sq₀ (chartDistance_nonneg _) (by positivity)).1
  rw [explicit_remainder_energy a k e hA hB]
  change ‖chartCoefficient a 0‖^2+(∑ i, ‖L i‖^2)+(∑ i, (e i)^2)+
    4*(∑ i, (chartMixedIm a i)^2) ≤ _
  calc
    _ = ‖chartCoefficient a 0‖^2+(∑ i, ‖L i‖^2)+((∑ i, (e i)^2)+
        4*(∑ i, (chartMixedIm a i)^2)) := by ring
    _ ≤ δ^2+((25/6)*δ)^2+((33/2)*δ)^2 := add_le_add (add_le_add hC₂ hL₂) hE₂
    _ = (1+(25/6 : ℝ)^2+(33/2 : ℝ)^2)*δ^2 := by ring
    _ ≤ (88/5 : ℝ)^2*δ^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ)
    _ = _ := by ring

/-- Sharp scalar energy transfer from the contact kernel to the actual
quadratic coefficients. The fixed mean and the imaginary correction do
not contribute to the potentially adverse cross term. -/
theorem explicit_quadratic_contact_cross (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (ha : ∀ i, chartSquares a i = k i+e i)
    (hb : chartMixedRe a = kernelMixed (Real.sqrt 13) k)
    (he : ∑ i, e i = 0) :
    gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) k)) -
      29*Real.sqrt (centerEnergy k)*Real.sqrt (∑ i, (e i)^2) ≤
      gamma^2*orbitEnergy (chartQuadratic a) := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let w := equilateralPhase
  let U := (w+2)^2
  let V := (χ : ℂ)*(w^2-1)+2*(1-w)
  let W := w^2-1
  let f := fun i => ((squareMean k : ℝ) : ℂ)*U+(centerMixed k i : ℂ)*V
  let z := fun i => (e i : ℂ)*W
  let Y := fun i => realForm (fun _ => 0) (chartMixedIm a) (singleExceptional w i)
  obtain ⟨b,hb₀,hw⟩ := explicit_orbitPhase_form false
  change w = exceptionalPoint r b at hw
  have hC := explicit_contact_cross_constants b hb₀
  dsimp only at hC
  rw [← hw] at hC
  have hC' : ‖W‖ ≤ 11/10 ∧ ‖V‖ ≤ 26 := hC
  have hkernel (i : Fin 3) :
      realForm k (kernelMixed r k) (singleExceptional w i) = f i := by
    rw [realForm_kernel,← centerMixed_diag k i]
    have hcR : χ*contactSlope r = 1 := contactChi_mul_contactSlope
    have hc : (χ : ℂ)*(contactSlope r : ℂ) = 1 := by exact_mod_cast hcR
    unfold f U V
    push_cast
    linear_combination ((centerMixed k i : ℂ)*(2*(1-w)))*hc
  have hmean : squareMean (chartSquares a) = squareMean k := by
    have hh := he
    simp only [Fin.sum_univ_three] at hh
    unfold squareMean
    rw [ha 0,ha 1,ha 2]
    linarith only [hh]
  have herror (i : Fin 3) :
      realForm (chartSquares a) (chartMixedRe a) (singleExceptional w i) = f i+z i := by
    rw [← hkernel i,hb,realForm_extract_mean,realForm_extract_mean k,
      hmean,ha i]
    unfold z W
    push_cast
    ring
  have hkF (i : Fin 3) : eval (orbitPoint i false).val
      (contactPolynomial (chartVector (Real.sqrt 13) k)) = f i :=
    (explicit_kernel_orbit_evaluation k i false).trans (hkernel i)
  have hkT (i : Fin 3) : eval (orbitPoint i true).val
      (contactPolynomial (chartVector (Real.sqrt 13) k)) = star (f i) := by
    rw [explicit_kernel_orbit_evaluation]
    change realForm k (kernelMixed r k) (singleExceptional (star w) i) = _
    rw [realForm_star,hkernel]
  have haF (i : Fin 3) : eval (orbitPoint i false).val (chartQuadratic a) =
      f i+z i+Complex.I*Y i := by
    rw [orbitPoint_single,chart_eval_single]
    change realForm (chartSquares a) (chartMixedRe a) (singleExceptional w i)+
      Complex.I*Y i = _
    rw [herror]
  have haT (i : Fin 3) : eval (orbitPoint i true).val (chartQuadratic a) =
      star (f i+z i)+Complex.I*star (Y i) := by
    rw [orbitPoint_single,chart_eval_single]
    change realForm (chartSquares a) (chartMixedRe a) (singleExceptional (star w) i)+
      Complex.I*realForm (fun _ => 0) (chartMixedIm a) (singleExceptional (star w) i) = _
    rw [realForm_star,realForm_star,herror]
  have h := paired_contact_cross_energy (squareMean k) (centerMixed k) e U V W Y he hC'.2 hC'.1
  unfold orbitEnergy
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hkF,hkT,haF,haT,norm_star,← two_mul,← mul_sum]
  change gamma^2*(2*(∑ i, ‖f i‖^2)/6) -
    29*Real.sqrt (centerEnergy k)*Real.sqrt (∑ i, (e i)^2) ≤ _
  have hR :
      (∑ i, (‖star (f i+z i)+Complex.I*star (Y i)‖^2+‖f i+z i+Complex.I*Y i‖^2)) =
      (∑ i, (‖f i+z i+Complex.I*Y i‖^2+‖star (f i+z i)+Complex.I*star (Y i)‖^2)) :=
    sum_congr rfl (fun _ _ => add_comm _ _)
  rw [hR]
  unfold centerEnergy
  convert h using 1; ring

theorem explicit_contact_cross_from_excess (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (ha : ∀ i, chartSquares a i = k i+e i)
    (hb : chartMixedRe a = kernelMixed (Real.sqrt 13) k)
    (he : ∑ i, e i = 0) {δ : ℝ}
    (hδ : Real.sqrt (∑ i, (e i)^2) ≤ 16*δ) :
    gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) k)) -
      464*Real.sqrt (centerEnergy k)*δ ≤ gamma^2*orbitEnergy (chartQuadratic a) := by
  have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 29*Real.sqrt (centerEnergy k) by positivity)
  have hc := explicit_quadratic_contact_cross a k e ha hb he
  nlinarith only [h,hc]

end Tridisk.ContactGeometry
