import Tridisk.ContactGeometry.LocalScalarChart
import Mathlib.Tactic

/-! Conditioning of the linear coefficients from two common rotations of
one conjugate half of the six equilateral norming contacts. -/
namespace Tridisk.ContactGeometry

open MvPolynomial Finset
open scoped Matrix ENNReal ComplexConjugate

private theorem phase_align (b : ℂ) : ∃ d : ℂ, ‖d‖ = 1 ∧ b*d = (‖b‖ : ℂ) := by
  by_cases hb : b = 0
  · exact ⟨1, norm_one, by simp [hb]⟩
  have hn := norm_pos_iff.mpr hb
  refine ⟨(conj b)/(‖b‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      div_self hn.ne']
  · rw [← mul_div_assoc, Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    field_simp [show (‖b‖ : ℂ) ≠ 0 by exact_mod_cast hn.ne']
    ring

/-- Two unit phases with opposite squares cancel the constant contribution,
while retaining at least three fifths of the aligned linear contribution. -/
private theorem phase_pair_bound (b c q : ℂ) (T : ℝ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → (c*v^2+b*v+q).re ≤ T) :
    3/5 * ‖b‖ + q.re ≤ T := by
  obtain ⟨d,hd,hbd⟩ := phase_align b
  let a : ℝ := Real.sqrt 2 / 2
  have ha2 : a^2 = (1/2 : ℝ) := by
    dsimp [a]
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : (3/5 : ℝ) ≤ a := by
    apply (sq_le_sq₀ (by norm_num) ha0).mp
    norm_num [ha2]
  let u : ℂ := ⟨a,a⟩
  let v : ℂ := ⟨a,-a⟩
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a*a+a*a = 1^2
    nlinarith only [ha2]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a*a+(-a)*(-a) = 1^2
    nlinarith only [ha2]
  have hs : u+v = ((2*a : ℝ) : ℂ) := by
    apply Complex.ext
    · change a+a = 2*a; ring
    · change a + (-a) = 0; ring
  have hsq : u^2+v^2=0 := by
    apply Complex.ext
    · simp [u,v,pow_two,Complex.add_re,Complex.mul_re]
    · simp [u,v,pow_two,Complex.add_im,Complex.mul_im]
      ring
  have ht₁ := h (d*u) (by rw [norm_mul,hd,hu,mul_one])
  have ht₂ := h (d*v) (by rw [norm_mul,hd,hv,mul_one])
  have hsum : (c*(d*u)^2+b*(d*u)+q)+(c*(d*v)^2+b*(d*v)+q) =
      ((‖b‖*(2*a) : ℝ) : ℂ)+2*q := by
    calc
      _ = (c*d^2)*(u^2+v^2)+(b*d)*(u+v)+2*q := by ring
      _ = _ := by rw [hsq,hs,hbd,mul_zero,zero_add]; push_cast; ring
  have hr := congrArg Complex.re hsum
  change (c*(d*u)^2+b*(d*u)+q).re+(c*(d*v)^2+b*(d*v)+q).re =
    ‖b‖*(2*a)+((2 : ℂ)*q).re at hr
  have hq : ((2 : ℂ)*q).re = 2*q.re := by simp [Complex.mul_re]
  rw [hq] at hr
  linarith only [ht₁,ht₂,hr,mul_le_mul_of_nonneg_right ha (norm_nonneg b)]

private theorem sum_norm_sq_le_three (l : Fin 3 → ℂ) :
    ‖∑ i, l i‖^2 ≤ 3 * (∑ i, ‖l i‖^2) := by
  have h := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun i _ => norm_nonneg (l i))).2
    (norm_sum_le Finset.univ l)
  refine h.trans ?_
  simp only [Fin.sum_univ_three]
  nlinarith only [sq_nonneg (‖l 0‖-‖l 1‖), sq_nonneg (‖l 0‖-‖l 2‖),
    sq_nonneg (‖l 1‖-‖l 2‖)]

private theorem singleton_energy (l : Fin 3 → ℂ) (w : ℂ) (hw : ‖w‖ = 1)
    (hw₁ : -(17/20 : ℝ) ≤ w.re) (hw₂ : w.re ≤ -(1/2 : ℝ)) :
    (36/25 : ℝ)*(∑ i, ‖l i‖^2) ≤
      ∑ i, ‖(∑ j, l j) + (w-1)*l i‖^2 := by
  let A := ∑ i, ‖l i‖^2
  let B := ‖∑ i, l i‖^2
  have hw' : w.re^2+w.im^2=1 := by
    have hz := Complex.sq_norm w
    rw [hw,Complex.normSq_apply] at hz
    nlinarith only [hz]
  have hE : (∑ i, ‖(∑ j, l j)+(w-1)*l i‖^2) =
      (2-2*w.re)*A+(1+2*w.re)*B := by
    have hbase : (∑ i, ‖(∑ j, l j)+(w-1)*l i‖^2) =
        ((w.re-1)^2+w.im^2)*A+(1+2*w.re)*B := by
      simp only [A,B,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
      ring
    have hsq : (w.re-1)^2+w.im^2=2-2*w.re := by nlinarith only [hw']
    rwa [hsq] at hbase
  have hc : (1+2*w.re)* (3*A) ≤ (1+2*w.re)*B :=
    mul_le_mul_of_nonpos_left (sum_norm_sq_le_three l) (by linarith only [hw₂])
  have hA : 0 ≤ A := sum_nonneg fun i _ => sq_nonneg _
  have hd := mul_le_mul_of_nonneg_right (show (36/25 : ℝ) ≤ 5+4*w.re by linarith only [hw₁]) hA
  rw [hE]
  linarith only [hc,hd,show (5+4*w.re)*A = (2-2*w.re)*A+(1+2*w.re)*(3*A) by ring]

private theorem linear_eval_singleton (l : Fin 3 → ℂ) (i : Fin 3) (e : Bool) :
    eval (orbitPoint i e).val (linearComponent l) =
      (∑ j, l j) + (orbitPhase e-1)*l i := by
  rw [eval_linearComponent]
  fin_cases i <;> simp [orbitPoint, Fin.sum_univ_three] <;> ring

private theorem real_part_rotated_chart (a : Fin 17 → ℝ) (z : Torus 3)
    (s : ℂ) (v : ℂ) (hv : ‖v‖ = 1) :
    let w : Fin 3 → ℂ := fun i => (conj v)*z.val i
    (conj s * v^2 * eval w (equilateralPolynomial+contactPolynomial a)).re =
      (conj s*chartCoefficient a 0*v^2 +
       conj s*eval z.val (chartLinear a)*v +
       conj s*(eval z.val equilateralPolynomial+eval z.val (chartQuadratic a))).re := by
  dsimp only
  have h : v*conj v = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hv]
    norm_num
  have h₂ : v^2*(conj v)^2 = 1 := by rw [← mul_pow,h,one_pow]
  have h₁ : v^2*conj v = v := by rw [pow_two,mul_assoc,h,mul_one]
  have hL : eval (fun i => conj v*z.val i) (chartLinear a) =
      conj v*eval z.val (chartLinear a) := by
    simp only [chartLinear,eval_linearComponent,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [chart_parts, map_add, map_add, map_add, eval_C, hL,
    eval_homogeneous_quadratic_scale equilateral_homogeneous,
    eval_homogeneous_quadratic_scale (chartQuadratic_homogeneous a)]
  congr 1
  calc
    _ = conj s*chartCoefficient a 0*v^2 +
        conj s*eval z.val (chartLinear a)*(v^2*conj v) +
        conj s*(eval z.val equilateralPolynomial + eval z.val (chartQuadratic a))*
         (v^2*(conj v)^2) := by ring
    _ = _ := by rw [h₁,h₂,mul_one]

/-- The two optimized rotations at a single equilateral contact give a
simultaneous bound for its linear and projected quadratic increments. -/
theorem explicit_linear_contact_probe (a : Fin 17 → ℝ) (i : Fin 3) (e : Bool) :
    (3/5 : ℝ)*equilateralSize*‖eval (orbitPoint i e).val (chartLinear a)‖ +
      (star (eval (orbitPoint i e).val equilateralPolynomial)*
        eval (orbitPoint i e).val (chartQuadratic a)).re ≤
      equilateralSize*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-
        equilateralSize) := by
  let p := equilateralPolynomial+contactPolynomial a
  let T := (polydiskNorm p).toReal
  let S := equilateralSize
  let L := fun (i : Fin 3) (e : Bool) => eval (orbitPoint i e).val (chartLinear a)
  let s := fun (i : Fin 3) (e : Bool) => eval (orbitPoint i e).val equilateralPolynomial
  have hS : 0 < S := equilateralSize_pos
  have hp (z : Torus 3) : ‖eval z.val p‖ ≤ T := by
    have h := ENNReal.toReal_mono (torusNorm_lt_top p).ne
      (le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val p‖) z)
    change ‖eval z.val p‖ ≤ (polydiskNorm p).toReal
    rw [polydiskNorm_eq_torusNorm]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  let z := orbitPoint i e
  let q := eval z.val (chartQuadratic a)
  let s' := s i e
  have hsn : ‖s'‖ = S := orbitPoint_equilateral_norm i e
  have hb := phase_pair_bound (conj s'*L i e) (conj s'*chartCoefficient a 0)
    (conj s'*(s'+q)) (S*T) (fun v hv => by
      let w : Torus 3 := ⟨fun j => conj v*z.val j,fun j => by
        rw [norm_mul,Complex.norm_conj,hv,z.property,one_mul]⟩
      rw [← real_part_rotated_chart a z s' v hv]
      change (conj s'*v^2*eval w.val p).re ≤ _
      exact (Complex.re_le_norm _).trans (by
        rw [norm_mul,norm_mul,Complex.norm_conj,hsn,norm_pow,hv,one_pow,mul_one]
        exact mul_le_mul_of_nonneg_left (hp w) hS.le))
  have hsq : (conj s'*s').re = S^2 := by
    rw [mul_comm,Complex.mul_conj,← Complex.sq_norm, Complex.ofReal_re,hsn]
  rw [norm_mul,Complex.norm_conj,hsn,mul_add,Complex.add_re,hsq] at hb
  change _ + (conj s'*q).re ≤ _
  linarith only [hb,show S*(T-S)=S*T-S^2 by ring,
    show (3/5 : ℝ)*(S*‖L i e‖)=(3/5)*S*‖L i e‖ by ring]

/-- The projected pure quadratic increment is controlled by scalar excess
at every contact, in the same unnormalized phase convention. -/
theorem explicit_quadratic_contact_probe (a : Fin 17 → ℝ) (i : Fin 3) (e : Bool) :
    (star (eval (orbitPoint i e).val equilateralPolynomial)*
      eval (orbitPoint i e).val (chartQuadratic a)).re ≤
      equilateralSize*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-
        equilateralSize) :=
  (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) equilateralSize_pos.le)
    (norm_nonneg _))).trans (explicit_linear_contact_probe a i e)

private theorem conditioning_consume (l L : Fin 3 → ℂ) (δ : ℝ)
    (hrow : (36/25 : ℝ)*(∑ i, ‖l i‖^2) ≤ ∑ i, ‖L i‖^2)
    (hsum : (3/5 : ℝ)*(∑ i, ‖L i‖) ≤ 3*δ) :
    (6/25 : ℝ)*Real.sqrt (∑ i, ‖l i‖^2) ≤ δ := by
  have hnorm : (6/5 : ℝ)*Real.sqrt (∑ i, ‖l i‖^2) ≤ ∑ i, ‖L i‖ := by
    have hu : 0 ≤ (6/5 : ℝ)*Real.sqrt (∑ i, ‖l i‖^2) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hv : 0 ≤ ∑ i, ‖L i‖ := sum_nonneg fun i _ => norm_nonneg _
    apply (sq_le_sq₀ hu hv).mp
    have hs : (∑ i, ‖L i‖^2) ≤ (∑ i, ‖L i‖)^2 := by
      simp only [Fin.sum_univ_three]
      nlinarith only [mul_nonneg (norm_nonneg (L 0)) (norm_nonneg (L 1)),
        mul_nonneg (norm_nonneg (L 0)) (norm_nonneg (L 2)),
        mul_nonneg (norm_nonneg (L 1)) (norm_nonneg (L 2))]
    have hx := Real.sq_sqrt (show 0 ≤ ∑ i, ‖l i‖^2 from sum_nonneg fun i _ => sq_nonneg _)
    rw [mul_pow,hx]
    calc
      _ = (36/25 : ℝ)*(∑ i, ‖l i‖^2) := by ring
      _ ≤ _ := hrow.trans hs
  linarith only [hnorm,hsum]

/-- The ordinary linear coefficient vector is controlled by the scalar excess
with the uniform coefficient `6/25`, which is larger than `109/500`. -/
theorem explicit_linear_conditioning_strong (a : Fin 17 → ℝ)
    (ha : (modelChartValue a).re = 0) :
    (6/25 : ℝ) * Real.sqrt (∑ i : Fin 3, ‖![chartCoefficient a 1,
      chartCoefficient a 2, chartCoefficient a 3] i‖^2) ≤
      (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal - equilateralSize := by
  let p := equilateralPolynomial+contactPolynomial a
  let T := (polydiskNorm p).toReal
  let S := equilateralSize
  let l : Fin 3 → ℂ := ![chartCoefficient a 1,chartCoefficient a 2,chartCoefficient a 3]
  let L := fun (i : Fin 3) (e : Bool) => eval (orbitPoint i e).val (chartLinear a)
  let s := fun (i : Fin 3) (e : Bool) => eval (orbitPoint i e).val equilateralPolynomial
  let Q := fun (i : Fin 3) (e : Bool) => (star (s i e)*eval (orbitPoint i e).val (chartQuadratic a)).re
  have hS : 0 < S := equilateralSize_pos
  have hpoint (i : Fin 3) (e : Bool) :
      (3/5 : ℝ)*S*‖L i e‖ + Q i e ≤ S*(T-S) := explicit_linear_contact_probe a i e
  have hzero : (∑ i, Q i false)+(∑ i, Q i true)=0 := by
    have hz := gauge_orbit_sum_zero a ha
    change (∑ t : Fin 3 × Bool, Q t.1 t.2)=0 at hz
    rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool] at hz
    simpa only [add_comm] using hz
  have hex : ∃ e : Bool, 0 ≤ ∑ i, Q i e := by
    by_cases h : 0 ≤ ∑ i, Q i false
    · exact ⟨false,h⟩
    · exact ⟨true,by linarith only [hzero,lt_of_not_ge h]⟩
  obtain ⟨e,he⟩ := hex
  have hsum : (3/5 : ℝ)*(∑ i, ‖L i e‖) ≤ 3*(T-S) := by
    have h := sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hpoint i e)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    have h' : S*((3/5 : ℝ)*∑ i, ‖L i e‖) ≤ S*(3*(T-S)) := by linarith only [h,he]
    exact le_of_mul_le_mul_left h' hS
  have hew : ‖orbitPhase e‖ = 1 := by cases e <;> simp [orbitPhase,equilateralPhase_norm]
  have her : (orbitPhase e).re = (Real.sqrt 13-7)/4 := by
    cases e <;> simp [orbitPhase,equilateralPhase,Complex.conj_re]
  have hrow : (36/25 : ℝ)*(∑ i, ‖l i‖^2) ≤ ∑ i, ‖L i e‖^2 := by
    have h := singleton_energy l (orbitPhase e) hew
      (by rw [her]; linarith only [sqrtThirteen_bounds.1])
      (by rw [her]; linarith only [sqrtThirteen_bounds.2])
    simpa only [L, chartLinear, l, linear_eval_singleton] using h
  exact conditioning_consume l (fun i => L i e) (T-S) hrow hsum

/-- Explicit v10 linear conditioning in the ordinary monomial chart. -/
theorem explicit_linear_conditioning (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0) :
    Real.sqrt (∑ i : Fin 3, ‖![chartCoefficient a 1,chartCoefficient a 2,
      chartCoefficient a 3] i‖^2) ≤
      ((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize)/(109/500) := by
  apply (le_div_iff₀ (by norm_num)).mpr
  have h := explicit_linear_conditioning_strong a ha
  linarith only [h, Real.sqrt_nonneg (∑ i : Fin 3, ‖![chartCoefficient a 1,
    chartCoefficient a 2,chartCoefficient a 3] i‖^2)]

end Tridisk.ContactGeometry
