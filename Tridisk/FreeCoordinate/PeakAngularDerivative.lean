import Tridisk.FreeCoordinate.PeakNegativeMatrix
import Tridisk.FreeCoordinate.AngularDerivatives

/-! The directional second derivative represented by the checked angular
matrix. The parameter follows one real angular direction on the torus. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates.PinnedDual
open scoped ComplexConjugate BigOperators

noncomputable def angularAmplitude (z : Fin 3 → ℂ) (m : Fin 9) : ℂ :=
  (((manuscriptCoefficients 22 m : ℤ) : ℝ) / 1000 : ℝ) *
    ((z 0 ^ (monomialDegree m 0).val * z 1 ^ (monomialDegree m 1).val) *
      z 2 ^ (monomialDegree m 2).val)

noncomputable def angularFrequency (x : Fin 3 → ℝ) (m : Fin 9) : ℂ :=
  ∑ i, (x i : ℂ) * (momentWeight i m : ℂ)

noncomputable def angularCurve (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ m, angularAmplitude z m * (angularFrequency x m * I) ^ n *
    exp ((angularFrequency x m * I) * (t : ℂ))

theorem angularCurve_hasDerivAt (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (angularCurve z x n) (angularCurve z x (n+1) t) t := by
  unfold angularCurve
  apply HasDerivAt.sum
  intro m hm
  let w := angularFrequency x m * I
  let a := angularAmplitude z m * w ^ n
  have h := ((hasDerivAt_id (t : ℂ)).const_mul w).cexp.const_mul a
  have h' := h.comp_ofReal
  simpa only [a, w, id_eq, pow_succ, mul_one, mul_assoc,
    mul_comm (exp _)] using h'

theorem angularCurve_deriv_second (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun θ => Complex.normSq (angularCurve z x 0 θ)) 0 =
      2 * (conj (angularCurve z x 1 0) * angularCurve z x 1 0 +
        conj (angularCurve z x 0 0) * angularCurve z x 2 0).re :=
  derivative_normSq_second (angularCurve_hasDerivAt z x 0) (angularCurve_hasDerivAt z x 1 0)

private theorem normalizedMoment_weight (z : Fin 3 → ℂ) (w : Fin 9 → ℤ) :
    normalizedMoment z w = ∑ m, (w m : ℂ) * angularAmplitude z m := by
  apply Finset.sum_congr rfl
  intro m hm
  simp only [normalizedMoment, angularAmplitude, Complex.ofReal_div, Complex.ofReal_intCast,
    Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem angularCurve_at_zero_zero (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    angularCurve z x 0 0 = normalizedMoment z (fun _ => 1) := by
  simp only [angularCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, pow_zero, mul_one,
    normalizedMoment_weight, Int.cast_one, one_mul]

theorem angularCurve_at_zero_one (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    angularCurve z x 1 0 = (∑ i, (x i : ℂ) * normalizedMoment z (momentWeight i)) * I := by
  simp only [angularCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, pow_one, mul_one,
    normalizedMoment_weight, angularFrequency, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem angularCurve_at_zero_two (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    angularCurve z x 2 0 =
      -(∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) *
        normalizedMoment z (fun m => momentWeight i m * momentWeight j m)) := by
  simp only [angularCurve, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_pow,
    I_sq, mul_neg, mul_one, Finset.sum_neg_distrib, normalizedMoment_weight, angularFrequency]
  push_cast
  rw [neg_inj]
  let V (m : Fin 9) (i : Fin 3) : ℂ := (x i : ℂ) * (momentWeight i m : ℂ)
  change (∑ m : Fin 9, angularAmplitude z m * (∑ i : Fin 3, V m i) ^ 2) = _
  have hsq (m : Fin 9) : (∑ i : Fin 3, V m i) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, V m i * V m j := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hsq, Finset.mul_sum]
  let f (m : Fin 9) (i j : Fin 3) := angularAmplitude z m * (V m i * V m j)
  change (∑ m, ∑ i, ∑ j, f m i j) = _
  calc
    _ = ∑ i, ∑ m, ∑ j, f m i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ m, f m i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => ?_
      dsimp [f,V]
      ring


theorem angularCurve_second_eq_matrix (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun θ => Complex.normSq (angularCurve z x 0 θ)) 0 =
      qform (angularMatrix z) x := by
  rw [angularCurve_deriv_second, angularCurve_at_zero_zero, angularCurve_at_zero_one,
    angularCurve_at_zero_two]
  have hI (a : ℂ) : conj (a * I) * (a * I) = conj a * a := by
    simp only [map_mul, conj_I]
    calc
      _ = -(conj a * a * I ^ 2) := by ring
      _ = _ := by simp [I_sq]
  rw [hI]
  let Q (i : Fin 3) := normalizedMoment z (momentWeight i)
  let P := normalizedMoment z (fun _ => 1)
  let R (i j : Fin 3) := normalizedMoment z (fun m => momentWeight i m * momentWeight j m)
  change 2 * ((conj (∑ i, (x i : ℂ) * Q i) * (∑ j, (x j : ℂ) * Q j)) +
    conj P * -(∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * R i j)).re = _
  have h1 : (conj (∑ i, (x i : ℂ) * Q i) * (∑ j, (x j : ℂ) * Q j)).re =
      ∑ i, ∑ j, x i * x j * (conj (Q i) * Q j).re := by
    simp only [map_sum, map_mul, conj_ofReal, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ((x i : ℂ) * conj (Q i)) * ((x j : ℂ) * Q j) =
      ((x i : ℂ) * (x j : ℂ)) * (conj (Q i) * Q j) by ring, ← Complex.ofReal_mul]
    simp
  have h2 : (conj P * -(∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * R i j)).re =
      -(∑ i, ∑ j, x i * x j * (conj P * R i j).re) := by
    simp only [mul_neg, Complex.neg_re, Finset.mul_sum, Complex.re_sum]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show conj P * ((x i : ℂ) * (x j : ℂ) * R i j) =
      ((x i : ℂ) * (x j : ℂ)) * (conj P * R i j) by ring, ← Complex.ofReal_mul]
    simp
  rw [Complex.add_re, h1, h2, ← sub_eq_add_neg]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, qform, angularMatrix, Complex.sub_re]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp [Q,P,R]
  ring



theorem peak_angular_directional_bound (k : Fin 4) (u x : Fin 3 → ℝ)
    (hu : ∀ i, (peakEndpoints k i).Encloses peakScale (u i)) :
    iteratedDeriv 2 (fun θ => Complex.normSq
      (angularCurve (fun l => chart (peakRotation k l) (u l)) x 0 θ)) 0 ≤
        -(1 / 1000 : ℝ) * ∑ i, x i ^ 2 := by
  rw [angularCurve_second_eq_matrix]
  exact angularMatrix_peak_strict k u x hu

theorem angularCurve_agrees_with_rotated_polynomial (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    angularCurve z x 0 t =
      pinnedValue (manuscriptCoefficients 22)
        (z 0 * exp ((x 0 : ℂ) * I * (t : ℂ)))
        (z 1 * exp ((x 1 : ℂ) * I * (t : ℂ)))
        (z 2 * exp ((x 2 : ℂ) * I * (t : ℂ))) / 1000 := by
  simp only [angularCurve, angularAmplitude, pinnedValue, pow_zero, mul_one, Finset.sum_div, mul_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  have harg : angularFrequency x m * I * (t : ℂ) =
      ((monomialDegree m 0).val : ℂ) * ((x 0 : ℂ) * I * (t : ℂ)) +
      ((monomialDegree m 1).val : ℂ) * ((x 1 : ℂ) * I * (t : ℂ)) +
      ((monomialDegree m 2).val : ℂ) * ((x 2 : ℂ) * I * (t : ℂ)) := by
    simp only [angularFrequency, momentWeight, Fin.sum_univ_three, Int.cast_natCast]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul]
  push_cast
  ring

noncomputable def angularRotate (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℂ :=
  fun i => z i * exp ((x i : ℂ) * I * (t : ℂ))

theorem angularAmplitude_rotate (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) (m : Fin 9) :
    angularAmplitude (angularRotate z x t) m =
      angularAmplitude z m * exp ((angularFrequency x m * I) * (t : ℂ)) := by
  have harg : angularFrequency x m * I * (t : ℂ) =
      ((monomialDegree m 0).val : ℂ) * ((x 0 : ℂ) * I * (t : ℂ)) +
      ((monomialDegree m 1).val : ℂ) * ((x 1 : ℂ) * I * (t : ℂ)) +
      ((monomialDegree m 2).val : ℂ) * ((x 2 : ℂ) * I * (t : ℂ)) := by
    simp only [angularFrequency, momentWeight, Fin.sum_univ_three, Int.cast_natCast]
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul]
  simp only [angularAmplitude, angularRotate, mul_pow]
  ring

theorem angularCurve_at_time_eq_rotated_at_zero (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (n : ℕ) (t : ℝ) :
    angularCurve z x n t = angularCurve (angularRotate z x t) x n 0 := by
  simp only [angularCurve, angularAmplitude_rotate, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem angularCurve_hasDerivAt_deriv_normSq (z : Fin 3 → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun θ => Complex.normSq (angularCurve z x 0 θ)))
      (qform (angularMatrix (angularRotate z x t)) x) t := by
  have h := derivative_normSq_second_hasDerivAt
    (angularCurve_hasDerivAt z x 0) (angularCurve_hasDerivAt z x 1 t)
  rw [angularCurve_at_time_eq_rotated_at_zero z x 0 t,
    angularCurve_at_time_eq_rotated_at_zero z x 1 t,
    angularCurve_at_time_eq_rotated_at_zero z x 2 t] at h
  rw [← angularCurve_deriv_second, angularCurve_second_eq_matrix] at h
  exact h

end Tridisk.FreeCoordinate

