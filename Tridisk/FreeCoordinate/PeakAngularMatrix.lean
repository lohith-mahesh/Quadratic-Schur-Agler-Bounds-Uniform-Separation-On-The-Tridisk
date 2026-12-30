import Tridisk.FreeCoordinate.PeakIntervalCharts
import Tridisk.Certificates.CheckedElimination

/-! An exact uniform negative bound for the angular second-variation matrix
on the four rational peak rectangles, including their boundary points. -/
namespace Tridisk.FreeCoordinate

open Complex Certificates
open scoped ComplexConjugate BigOperators

def peakRotation : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,1,3], ![1,1,1], ![2,2,0], ![2,2,2]]
def peakLower : Fin 4 → Fin 3 → ℤ :=
  ![![7609,9528,5939], ![9528,7609,5939], ![1353,237,2542], ![237,1353,2542]]
def peakUpper : Fin 4 → Fin 3 → ℤ :=
  ![![7615,9535,5946], ![9535,7615,5946], ![1359,243,2549], ![243,1359,2549]]
def peakEndpoints (k : Fin 4) (i : Fin 3) : Interval :=
  ⟨peakLower k i * 1000000, peakUpper k i * 1000000⟩

theorem peakEndpoints_contains_iff (k : Fin 4) (i : Fin 3) (u : ℝ) :
    (peakEndpoints k i).Encloses peakScale u ↔
      (peakLower k i : ℝ) / 10000 ≤ u ∧ u ≤ (peakUpper k i : ℝ) / 10000 := by
  simp only [peakEndpoints, Interval.Encloses, Int.cast_mul, Int.cast_ofNat, peakScale]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hlo])
    · exact (le_div_iff₀ (by norm_num)).2 (by linarith only [hhi])
  · rintro ⟨hlo,hhi⟩
    have hl := (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hlo
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hhi
    exact ⟨by linarith only [hl], by linarith only [hh]⟩


def peakMonomial (a : Fin 3 → ComplexInterval) (m : Fin 9) : ComplexInterval :=
  let p (i : Fin 3) := match (monomialDegree m i).val with
    | 0 => realInterval 1 1
    | 1 => a i
    | _ => ComplexInterval.mul peakScale (a i) (a i)
  ComplexInterval.mul peakScale (ComplexInterval.mul peakScale (p 0) (p 1)) (p 2)

private theorem complexInterval_finSum {n : ℕ} {a : Fin n → ComplexInterval} {z : Fin n → ℂ}
    (h : ∀ i, (a i).Encloses peakScale (z i)) :
    (((List.finRange n).map a).foldr ComplexInterval.add (realInterval 0 1)).Encloses
      peakScale (∑ i, z i) := by
  induction n with
  | zero => simpa using realInterval_sound 0 1 (by decide)
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map, Fin.sum_univ_succ]
    exact ComplexInterval.encloses_add (h 0) (ih (fun i => h i.succ))

noncomputable def normalizedMoment (z : Fin 3 → ℂ) (w : Fin 9 → ℤ) : ℂ :=
  ∑ m, (((w m * manuscriptCoefficients 22 m : ℤ) : ℝ) / 1000 : ℝ) *
    ((z 0 ^ (monomialDegree m 0).val * z 1 ^ (monomialDegree m 1).val) *
      z 2 ^ (monomialDegree m 2).val)

def momentInterval (a : Fin 3 → ComplexInterval) (w : Fin 9 → ℤ) : ComplexInterval :=
  ((List.finRange 9).map fun m => ComplexInterval.mul peakScale
    (realInterval (w m * manuscriptCoefficients 22 m) 1000) (peakMonomial a m)).foldr
      ComplexInterval.add (realInterval 0 1)

theorem momentInterval_sound {a : Fin 3 → ComplexInterval} {z : Fin 3 → ℂ}
    (ha : ∀ i, (a i).Encloses peakScale (z i)) (w : Fin 9 → ℤ) :
    (momentInterval a w).Encloses peakScale (normalizedMoment z w) := by
  apply complexInterval_finSum
  intro m
  have hpow (k i : Fin 3) : (match k.val with
      | 0 => realInterval 1 1
      | 1 => a i
      | _ => ComplexInterval.mul peakScale (a i) (a i)).Encloses peakScale (z i ^ k.val) := by
    fin_cases k
    · simpa [Matrix.cons_val_zero] using realInterval_sound 1 1 (by decide)
    · simpa using ha i
    · simpa [pow_two] using ComplexInterval.encloses_mul peakScale_pos (ha i) (ha i)
  exact ComplexInterval.encloses_mul peakScale_pos (realInterval_sound _ _ (by decide))
    (ComplexInterval.encloses_mul peakScale_pos
      (ComplexInterval.encloses_mul peakScale_pos (hpow _ 0) (hpow _ 1)) (hpow _ 2))

def momentWeight (i : Fin 3) (m : Fin 9) : ℤ := (monomialDegree m i).val

private def conjInterval (a : ComplexInterval) : ComplexInterval := ⟨a.re, a.im.neg⟩

private theorem conjInterval_sound {a : ComplexInterval} {z : ℂ}
    (h : a.Encloses peakScale z) : (conjInterval a).Encloses peakScale (conj z) :=
  ⟨h.1, Interval.encloses_neg h.2⟩

noncomputable def angularMatrix (z : Fin 3 → ℂ) (i j : Fin 3) : ℝ :=
  2 * ((conj (normalizedMoment z (momentWeight i)) * normalizedMoment z (momentWeight j) -
    conj (normalizedMoment z (fun _ => 1)) *
      normalizedMoment z (fun m => momentWeight i m * momentWeight j m)).re)

def angularMatrixInterval (a : Fin 3 → ComplexInterval) (i j : Fin 3) : Interval :=
  let E := momentInterval a
  let V := fun u v => (ComplexInterval.mul peakScale (conjInterval (E u)) (E v)).re
  let K := (V (momentWeight i) (momentWeight j)).sub (V (fun _ => 1)
    (fun m => momentWeight i m * momentWeight j m))
  K.add K

theorem angularMatrixInterval_sound {a : Fin 3 → ComplexInterval} {z : Fin 3 → ℂ}
    (ha : ∀ i, (a i).Encloses peakScale (z i)) (i j : Fin 3) :
    (angularMatrixInterval a i j).Encloses peakScale (angularMatrix z i j) := by
  have h (u v : Fin 9 → ℤ) := (ComplexInterval.encloses_mul peakScale_pos
    (conjInterval_sound (momentInterval_sound ha u)) (momentInterval_sound ha v)).1
  have hh := Interval.encloses_sub (h (momentWeight i) (momentWeight j))
    (h (fun _ => 1) (fun m => momentWeight i m * momentWeight j m))
  simpa only [angularMatrixInterval, angularMatrix, Complex.sub_re, two_mul] using
    Interval.encloses_add hh hh

def peakTransposition (k : Fin 4) (i : Fin 3) : Fin 3 :=
  if k.val % 2 = 1 then ![1,0,2] i else i

def peakCenter (k : Fin 4) (i j : Fin 3) : ℤ :=
  let A : Fin 3 → Fin 3 → ℤ := ![![-7705,7162,3089], ![7162,-9345,-2713], ![3089,-2713,-1481]]
  A (peakTransposition k i) (peakTransposition k j)

def peakError (k : Fin 4) (i j : Fin 3) : ℤ :=
  let E : Fin 3 → Fin 3 → ℤ := ![![66,40,20], ![40,95,25], ![20,25,22]]
  E (peakTransposition k i) (peakTransposition k j)

def peakChart (k : Fin 4) (i : Fin 3) : ComplexInterval :=
  chartInterval (peakRotation k i) (peakEndpoints k i)

def peakBoundsCheck (k : Fin 4) (i j : Fin 3) : Bool :=
    let B := angularMatrixInterval (peakChart k) i j
    decide ((peakCenter k i j - peakError k i j) * 1000000 ≤ B.lower ∧
      B.upper ≤ (peakCenter k i j + peakError k i j) * 1000000)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem peakBoundsCheck_true (k : Fin 4) (i j : Fin 3) : peakBoundsCheck k i j = true := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem angularMatrix_peak_error (k : Fin 4) (u : Fin 3 → ℝ)
    (hu : ∀ i, (peakEndpoints k i).Encloses peakScale (u i)) (i j : Fin 3) :
    |10000 * angularMatrix (fun l => chart (peakRotation k l) (u l)) i j - peakCenter k i j| ≤
      peakError k i j := by
  have h := angularMatrixInterval_sound
    (fun l => chartInterval_sound (peakRotation k l) (hu l)) i j
  have hB := of_decide_eq_true (peakBoundsCheck_true k i j)
  rcases hB with ⟨hlo, hhi⟩
  have hlo' := (show (((peakCenter k i j - peakError k i j) * 1000000 : ℤ) : ℝ) ≤ _ by
    exact_mod_cast hlo).trans h.1
  have hhi' := h.2.trans (show _ ≤ (((peakCenter k i j + peakError k i j) * 1000000 : ℤ) : ℝ) by
    exact_mod_cast hhi)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat, peakScale] at hlo' hhi'
  exact abs_le.mpr ⟨by linarith only [hlo'], by linarith only [hhi']⟩

end Tridisk.FreeCoordinate

