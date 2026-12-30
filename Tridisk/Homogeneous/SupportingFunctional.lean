import Tridisk.Homogeneous.EquilateralUpper

/-! The supporting functional on the permutation and conjugation orbit
of the equilateral norming point. -/

namespace Tridisk

open scoped ENNReal
open ComplexConjugate

/-- The scalar norm at the equilateral witness. -/
noncomputable def equilateralSize : ℝ := 3 * (alpha + 1) / gamma

theorem equilateralSize_pos : 0 < equilateralSize :=
  div_pos (by linarith only [alpha_bounds.1]) gamma_pos

/-- The two possible singleton phases in the conjugation orbit. -/
noncomputable def orbitPhase (e : Bool) : ℂ :=
  if e then conj equilateralPhase else equilateralPhase

/-- The singleton can occupy each of the three coordinate positions. -/
noncomputable def orbitPoint (i : Fin 3) (e : Bool) : Torus 3 :=
  ⟨fun j => if i = j then orbitPhase e else 1, by
    intro j
    by_cases h : i = j
    · cases e <;> simp [h, orbitPhase, equilateralPhase_norm]
    · simp [h]⟩

private noncomputable def orbitQuadratic (w : ℂ) : ℂ :=
  symmetricQuadratic (alpha : ℂ) (-1) 1 1 w

private theorem orbitQuadratic_conj (w : ℂ) :
    orbitQuadratic (conj w) = conj (orbitQuadratic w) := by
  simp only [orbitQuadratic, symmetricQuadratic, map_add, map_mul, map_pow,
    map_neg, map_one, map_ofNat, Complex.conj_ofReal]

private theorem eval_orbitPoint (i : Fin 3) (e : Bool) :
    MvPolynomial.eval (orbitPoint i e).val equilateralPolynomial =
      orbitQuadratic (orbitPhase e) := by
  rw [equilateralPolynomial, eval_symmetricCoefficients]
  fin_cases i <;> simp [orbitPoint, orbitQuadratic, symmetricQuadratic] <;> ring

private theorem orbitQuadratic_norm (e : Bool) :
    ‖orbitQuadratic (orbitPhase e)‖ = equilateralSize := by
  have h : ‖orbitQuadratic equilateralPhase‖ = equilateralSize := by
    apply (sq_eq_sq₀ (norm_nonneg _) equilateralSize_pos.le).mp
    exact (Complex.sq_norm _).trans equilateral_normSq_attains
  cases e
  · simpa [orbitPhase] using h
  · simpa [orbitPhase, orbitQuadratic_conj] using h

/-- The degree-two norming functional, extended to all tridisk polynomials
by the same six weighted evaluations. -/
noncomputable def supportingFunctional (p : Polynomial 3) : ℂ :=
  (∑ i : Fin 3, ∑ e : Bool,
    conj (orbitQuadratic (orbitPhase e)) * MvPolynomial.eval (orbitPoint i e).val p) /
      (6 * (equilateralSize : ℂ))

theorem supportingFunctional_add (p q : Polynomial 3) :
    supportingFunctional (p + q) = supportingFunctional p + supportingFunctional q := by
  simp only [supportingFunctional, map_add, mul_add, Finset.sum_add_distrib, add_div]

theorem supportingFunctional_C_mul (a : ℂ) (p : Polynomial 3) :
    supportingFunctional (MvPolynomial.C a * p) = a * supportingFunctional p := by
  simp only [supportingFunctional, map_mul, MvPolynomial.eval_C, mul_left_comm _ a,
    ← Finset.mul_sum, mul_div_assoc]

theorem supportingFunctional_le_torusNorm (p : Polynomial 3) :
    ENNReal.ofReal ‖supportingFunctional p‖ ≤ torusNorm p := by
  by_cases htop : torusNorm p = ⊤
  · rw [htop]; exact le_top
  have hp (i : Fin 3) (e : Bool) :
      ‖MvPolynomial.eval (orbitPoint i e).val p‖ ≤ (torusNorm p).toReal := by
    have h := le_iSup (fun z : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval z.val p‖)
      (orbitPoint i e)
    exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le (ENNReal.toReal_mono htop h)
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  rw [supportingFunctional, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos equilateralSize_pos]
  rw [show ‖(6 : ℂ)‖ = 6 by norm_num]
  apply (div_le_iff₀ (mul_pos (by norm_num) equilateralSize_pos)).2
  calc
    _ ≤ ∑ i : Fin 3, ∑ e : Bool, ‖conj (orbitQuadratic (orbitPhase e)) *
        MvPolynomial.eval (orbitPoint i e).val p‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _e : Bool, equilateralSize * (torusNorm p).toReal := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro e _
      rw [norm_mul, Complex.norm_conj, orbitQuadratic_norm]
      exact mul_le_mul_of_nonneg_left (hp i e) equilateralSize_pos.le
    _ = (torusNorm p).toReal * (6 * equilateralSize) := by simp; ring

private theorem orbitQuadratic_eq (w : ℂ) :
    orbitQuadratic w = (alpha : ℂ) * (2 + w ^ 2) - 2 * (1 + 2 * w) := by
  unfold orbitQuadratic symmetricQuadratic
  ring

private theorem orbitDiagonal_re :
    (conj (orbitQuadratic equilateralPhase) * (2 + equilateralPhase ^ 2)).re =
      3 * equilateralSize / gamma := by
  let w := equilateralPhase
  have hnorm : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [show ‖w‖ = 1 from equilateralPhase_norm, Complex.normSq_apply] at h
    nlinarith only [h]
  change (conj (orbitQuadratic w) * (2 + w ^ 2)).re = _
  have hform : (conj (orbitQuadratic w) * (2 + w ^ 2)).re =
      alpha * (1 + 8 * w.re ^ 2) - 2 * (1 + 6 * w.re + 2 * w.re ^ 2) := by
    rw [orbitQuadratic_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, pow_two]
    linear_combination
      (alpha * (w.re ^ 2 + w.im ^ 2 - 3) - 4 * w.re + 2) * hnorm
  rw [hform, show w.re = (Real.sqrt 13 - 7) / 4 from rfl]
  rw [equilateralSize, mul_div_assoc, div_div, ← pow_two, gamma_sq]
  conv_rhs => rw [← mul_div_assoc]
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by positivity)
  apply (eq_div_iff (show (35 + 13 * Real.sqrt 13) / 54 ≠ 0 by positivity)).2
  unfold alpha
  linear_combination ((13 * Real.sqrt 13 ^ 2 - 173 * Real.sqrt 13 + 168) / 648) * hs

private theorem orbitMixed_re :
    (conj (orbitQuadratic equilateralPhase) * (1 + 2 * equilateralPhase)).re =
      -(3 * equilateralSize / gamma) / 2 := by
  let q := orbitQuadratic equilateralPhase
  have hnorm : Complex.normSq q = equilateralSize ^ 2 := by
    rw [← Complex.sq_norm, show ‖q‖ = equilateralSize from orbitQuadratic_norm false]
  have h : Complex.normSq q =
      alpha * (conj q * (2 + equilateralPhase ^ 2)).re -
        2 * (conj q * (1 + 2 * equilateralPhase)).re := by
    have hq : conj q * q =
        (alpha : ℂ) * (conj q * (2 + equilateralPhase ^ 2)) -
          2 * (conj q * (1 + 2 * equilateralPhase)) := by
      conv_lhs => arg 2; rw [show q = _ from orbitQuadratic_eq _]
      ring
    calc
      Complex.normSq q = (conj q * q).re := by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      _ = _ := by
        rw [hq, Complex.sub_re]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero]
  rw [hnorm, show q = orbitQuadratic equilateralPhase from rfl, orbitDiagonal_re] at h
  have hscale : equilateralSize ^ 2 = (alpha + 1) * (3 * equilateralSize / gamma) := by
    unfold equilateralSize
    ring
  linarith only [h, hscale]


private noncomputable def orbitMonomial (i j : Fin 3) (w : ℂ) : ℂ :=
  if i = j then 2 + w ^ 2 else 1 + 2 * w

private theorem orbitMonomial_sum (i j : Fin 3) (e : Bool) :
    (∑ k : Fin 3, MvPolynomial.eval (orbitPoint k e).val
      (MvPolynomial.X i * MvPolynomial.X j)) = orbitMonomial i j (orbitPhase e) := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [orbitMonomial, orbitPoint, Fin.sum_univ_three, pow_two] <;> ring

private theorem orbitMonomial_conj (i j : Fin 3) (w : ℂ) :
    orbitMonomial i j (conj w) = conj (orbitMonomial i j w) := by
  by_cases h : i = j <;> simp only [orbitMonomial, h, if_true, if_false, map_add,
    map_one, map_ofNat, map_mul, map_pow]

theorem supportingFunctional_moment (i j : Fin 3) :
    supportingFunctional (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then ((1 / gamma : ℝ) : ℂ) else ((-1 / (2 * gamma) : ℝ) : ℂ) := by
  unfold supportingFunctional
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orbitMonomial_sum]
  rw [Fintype.sum_bool]
  let z := conj (orbitQuadratic equilateralPhase) * orbitMonomial i j equilateralPhase
  have hz : conj (orbitQuadratic (orbitPhase true)) * orbitMonomial i j (orbitPhase true) =
      conj z := by
    simp only [orbitPhase, if_true, z, orbitQuadratic_conj, orbitMonomial_conj, map_mul]
  rw [hz]
  change (conj z + z) / (6 * ↑equilateralSize) = _
  rw [add_comm (conj z), Complex.add_conj]
  have hc : ((2 * z.re : ℝ) : ℂ) / (6 * ↑equilateralSize) =
      (((2 * z.re) / (6 * equilateralSize) : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  by_cases h : i = j
  · simp only [h, if_true, z, orbitMonomial]
    rw [orbitDiagonal_re]
    congr 1
    field_simp [equilateralSize_pos.ne', gamma_pos.ne']
    ring
  · simp only [h, if_false, z, orbitMonomial]
    rw [orbitMixed_re]
    congr 1
    field_simp [equilateralSize_pos.ne', gamma_pos.ne']
    ring

theorem supportingFunctional_norming :
    supportingFunctional equilateralPolynomial = (equilateralSize : ℂ) := by
  unfold supportingFunctional
  simp_rw [eval_orbitPoint, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm,
    orbitQuadratic_norm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr equilateralSize_pos.ne']
  ring

theorem supportingFunctional_norming_eq :
    ENNReal.ofReal ‖supportingFunctional equilateralPolynomial‖ =
      torusNorm equilateralPolynomial := by
  rw [supportingFunctional_norming, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos equilateralSize_pos, equilateralPolynomial_torusNorm]
  rfl

theorem supportingFunctional_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial 3) :
    supportingFunctional (∑ i ∈ s, f i) = ∑ i ∈ s, supportingFunctional (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportingFunctional]
  | insert i s hi ih => simp [Finset.sum_insert, hi, supportingFunctional_add, ih]

theorem supportingFunctional_symmetric (a b : ℂ) :
    supportingFunctional (quadraticPolynomial (symmetricCoefficients a b)) =
      equilateralPair a b / (gamma : ℂ) := by
  rw [quadraticPolynomial, equilateralPair_eq]
  simp only [supportingFunctional_sum, supportingFunctional_C_mul, supportingFunctional_moment]
  simp only [symmetricCoefficients, Fin.sum_univ_three, if_true, eq_self_iff_true,
    if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (0 : Fin 3) ≠ 2),
    if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
    if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem supportingFunctional_moment_scaled (i j : Fin 3) :
    (gamma : ℂ) * supportingFunctional (MvPolynomial.X i * MvPolynomial.X j) =
      (equilateralGram i j : ℂ) := by
  rw [supportingFunctional_moment, equilateralGram_entry]
  simp only [apply_ite]
  by_cases h : i = j
  · simp only [h, if_true]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [gamma_pos.ne']
  · simp only [h, if_false]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [gamma_pos.ne']
    ring

theorem orbitPoint_equilateral_norm (i : Fin 3) (e : Bool) :
    ‖MvPolynomial.eval (orbitPoint i e).val equilateralPolynomial‖ = equilateralSize := by
  rw [eval_orbitPoint]
  exact orbitQuadratic_norm e

theorem supportingFunctional_eq_orbit_pairs (p : Polynomial 3) :
    supportingFunctional p =
      (∑ i : Fin 3, ∑ e : Bool,
        conj (MvPolynomial.eval (orbitPoint i e).val equilateralPolynomial) *
          MvPolynomial.eval (orbitPoint i e).val p) / (6 * (equilateralSize : ℂ)) := by
  simp [supportingFunctional, eval_orbitPoint]

end Tridisk
