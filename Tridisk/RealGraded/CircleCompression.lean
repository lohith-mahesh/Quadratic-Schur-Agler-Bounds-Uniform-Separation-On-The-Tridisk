import Tridisk.RealGraded.MatrixCompression
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The circle averaging uses a finite roots-of-unity quadrature, depending
only on the degree of the matrix polynomial. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix

noncomputable section

def rootPhase (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

private theorem rootPhase_primitive {m : ℕ} (hm : 0 < m) :
    IsPrimitiveRoot (rootPhase m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

theorem rootPhase_norm {m : ℕ} (hm : 0 < m) : ‖rootPhase m‖ = 1 :=
  (rootPhase_primitive hm).norm'_eq_one hm.ne'

private theorem conj_mul_unit {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm]
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj', hz]
  norm_num

private theorem phase_sum_pow {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    (∑ j : Fin m, (rootPhase m ^ j.val) ^ t) = 0 := by
  have hp := rootPhase_primitive (show 0 < m by omega)
  have hne := hp.pow_ne_one_of_pos_of_lt ht htm
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hne.symm)
  simp_rw [← pow_mul, mul_comm (_ : ℕ) t, pow_mul]
  rw [Fin.sum_univ_eq_sum_range, mul_neg_geom_sum, ← pow_mul, mul_comm t m,
    pow_mul, hp.pow_eq_one, one_pow, sub_self]

private theorem phase_sum_ge {m d e : ℕ} (he : e < m) (hde : d ≤ e) :
    (∑ j : Fin m, star (rootPhase m ^ j.val) ^ d * (rootPhase m ^ j.val) ^ e) =
      if d = e then (m : ℂ) else 0 := by
  have hm : 0 < m := by omega
  have hz (j : Fin m) : star (rootPhase m ^ j.val) * rootPhase m ^ j.val = 1 :=
    conj_mul_unit (by simp [norm_pow, rootPhase_norm hm])
  by_cases h : d = e
  · subst e
    simp_rw [← mul_pow, hz, one_pow]
    simp
  · rw [if_neg h]
    have heq : (∑ j : Fin m, star (rootPhase m ^ j.val) ^ d * (rootPhase m ^ j.val) ^ e) =
        ∑ j : Fin m, (rootPhase m ^ j.val) ^ (e-d) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [show e = d + (e-d) by omega, pow_add, ← mul_assoc,
        ← mul_pow, hz, one_pow, one_mul]
    rw [heq]
    exact phase_sum_pow (by omega) (by omega)

theorem phase_sum {m d e : ℕ} (hd : d < m) (he : e < m) :
    (∑ j : Fin m, star (rootPhase m ^ j.val) ^ d * (rootPhase m ^ j.val) ^ e) =
      if d = e then (m : ℂ) else 0 := by
  by_cases h : d ≤ e
  · exact phase_sum_ge he h
  · have hh := congrArg (starRingEnd ℂ) (phase_sum_ge hd (show e ≤ d by omega))
    simpa [map_sum, ← starRingEnd_apply, mul_comm, if_neg (show d ≠ e by omega),
      if_neg (show e ≠ d by omega)] using hh

variable {n a s : Type*} [Fintype n] [Fintype a] [Fintype s]
  [DecidableEq n] [DecidableEq a] [DecidableEq s]

/-- Orthogonalize the grades by adjoining a uniform finite circle variable. -/
def phaseColumns (m : ℕ) (A : Matrix s (Grade n) ℂ) :
    Matrix (s × Fin m) (Grade n) ℂ :=
  fun t b => ((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹ * A t.1 b *
    (rootPhase m ^ t.2.val) ^ grade b

private theorem phase_factor {m : ℕ} (hm : 0 < m) :
    star (((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (m : ℝ) : ℝ) : ℂ)⁻¹) =
      (m : ℂ)⁻¹ := by
  have hs : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two]
  exact congrArg Inv.inv (by exact_mod_cast hs)

omit [Fintype n] [DecidableEq n] [DecidableEq s] in
theorem phase_word_entry {m : ℕ} (hm : 0 < m) (U W : Matrix s (Grade n) ℂ)
    (z : s → Fin 3 → ℂ) (l : List (Fin 3)) (b c : Grade n)
    (hb : grade b < m) (hc : grade c + l.length < m) :
    (∑ t : s × Fin m, star (phaseColumns m U t b) *
        wordValue (fun i => rootPhase m ^ t.2.val * z t.1 i) l *
        phaseColumns m W t c) =
      if grade b = grade c + l.length then
        ∑ t : s, star (U t b) * wordValue (z t) l * W t c
      else 0 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Fintype.sum_prod_type]
  have hinner (t : s) :
      (∑ j : Fin m, star (phaseColumns m U (t,j) b) *
        wordValue (fun i => rootPhase m ^ j.val * z t i) l *
        phaseColumns m W (t,j) c) =
      ((m : ℂ)⁻¹ * (star (U t b) * wordValue (z t) l * W t c)) *
        (∑ j : Fin m, star (rootPhase m ^ j.val) ^ grade b *
          (rootPhase m ^ j.val) ^ (grade c + l.length)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [wordValue_phase, phaseColumns, phaseColumns, pow_add]
    simp only [StarMul.star_mul, star_pow]
    rw [← phase_factor hm]
    ring
  simp_rw [hinner, phase_sum hb hc]
  by_cases h : grade b = grade c + l.length
  · simp only [if_pos h]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm ((m:ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hmC, mul_one]
  · simp [h]

/-- The grade-wise part of a matrix; cross-grade entries are discarded. -/
def gradeDiagonal (B : Matrix (Grade n) (Grade n) ℂ) :
    Matrix (Grade n) (Grade n) ℂ :=
  fun i j => if grade i = grade j then B i j else 0

omit [Fintype n] [DecidableEq n] [DecidableEq s] in
theorem phaseColumns_gram {m : ℕ} (hm : 2 < m) (U : Matrix s (Grade n) ℂ) :
    (phaseColumns m U)ᴴ * phaseColumns m U = gradeDiagonal (Uᴴ * U) := by
  ext b c
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, gradeDiagonal, wordValue]
    using phase_word_entry (by omega) U U (fun _ _ => 1) [] b c
      ((grade_le_two b).trans_lt hm) (by simpa using (grade_le_two c).trans_lt hm)

def degreeBudget (p : a → a → Polynomial 3) : ℕ :=
  ∑ i, ∑ j, ∑ d ∈ (p i j).support, (monomialLetters d).length

omit [DecidableEq a] in
private theorem length_le_budget (p : a → a → Polynomial 3)
    (i j : a) {d : Fin 3 →₀ ℕ} (hd : d ∈ (p i j).support) :
    (monomialLetters d).length ≤ degreeBudget p :=
  calc
    _ ≤ ∑ d ∈ (p i j).support, (monomialLetters d).length :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
    _ ≤ ∑ j, ∑ d ∈ (p i j).support, (monomialLetters d).length :=
      Finset.single_le_sum (f := fun j => ∑ d ∈ (p i j).support, (monomialLetters d).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ degreeBudget p := by
      unfold degreeBudget
      exact Finset.single_le_sum (f := fun i => ∑ j, ∑ d ∈ (p i j).support,
        (monomialLetters d).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem phase_compression_polynomial (p : a → a → Polynomial 3)
    (u v : Fin 3 → n → ℂ) (U W : Matrix s (Grade n) ℂ) (z : s → Fin 3 → ℂ)
    (B : ℂ)
    (h : ∀ b c l, grade b = grade c + l.length →
      wordBlock u v l b c = B * ∑ t, star (U t b) * wordValue (z t) l * W t c) :
    let m := degreeBudget p + 3
    gradedEval p u v =
      B • (amplify (a := a) (phaseColumns m U)ᴴ *
        bySample (fun t : s × Fin m =>
          scalarEval p (fun i => rootPhase m ^ t.2.val * z t.1 i)) *
        amplify (a := a) (phaseColumns m W)) := by
  classical
  dsimp only
  let m := degreeBudget p + 3
  change gradedEval p u v = B • (amplify (a := a) (phaseColumns m U)ᴴ *
    bySample (fun t : s × Fin m => scalarEval p (fun i => rootPhase m ^ t.2.val * z t.1 i)) *
    amplify (a := a) (phaseColumns m W))
  ext b c
  rw [Matrix.smul_apply, smul_eq_mul, compression_entry]
  simp only [gradedEval, scalarEval_eq_sum, MvPolynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hb : grade b.2 < m := (grade_le_two b.2).trans_lt (by dsimp [m]; omega)
  have hc : grade c.2 + (monomialLetters d).length < m := by
    have h₀ := grade_le_two c.2
    have h₁ := length_le_budget p b.1 c.1 hd
    dsimp [m]
    omega
  rw [← Finset.mul_sum]
  have he :
      (∑ t : s × Fin m, star (phaseColumns m U t b.2) *
        ((p b.1 c.1).coeff d *
          wordValue (fun i => rootPhase m ^ t.2.val * z t.1 i) (monomialLetters d)) *
        phaseColumns m W t c.2) =
      (p b.1 c.1).coeff d *
        ∑ t : s × Fin m, star (phaseColumns m U t b.2) *
          wordValue (fun i => rootPhase m ^ t.2.val * z t.1 i) (monomialLetters d) *
          phaseColumns m W t c.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [he, phase_word_entry (by dsimp [m]; omega) U W z _ _ _ hb hc]
  by_cases hh : grade b.2 = grade c.2 + (monomialLetters d).length
  · rw [if_pos hh, h _ _ _ hh]
    ring
  · rw [if_neg hh, wordBlock_support u v _ _ _ hh, mul_zero, mul_zero]

end

end Tridisk.RealGraded
