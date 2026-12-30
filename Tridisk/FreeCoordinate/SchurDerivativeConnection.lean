import Tridisk.FreeCoordinate.SchurStationaryConnection
import Tridisk.FreeCoordinate.SchurDerivativeData
import Tridisk.FreeCoordinate.SchurFirstVariation

/-! Identify the real entries of the numerical Schur replay with the
derivatives of the original moving five-jet matrix. -/

namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open Complex SchurJetEnclosures SchurVelocity
open scoped BigOperators ComplexConjugate Topology

theorem originalContactCoefficients_eq : originalContactCoefficients = coefficients := by
  funext j
  fin_cases j <;>
    norm_num [originalContactCoefficients, coefficients, coefficientNumerator]

private theorem first_eq_contactJetMoment (a : Fin 10 → ℂ) (z : Fin 3 → ℂ)
    (i : Fin 3) :
    first a (contactJetMonomial z) i = I * contactJetMoment a z i := by
  simp only [first, value, angularMonomial, contactJetMoment, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem movingValue_eq_contactJetValueVariation (x : Fin 3 → ℂ) (k : Fin 4) :
    movingValue x k = contactJetValueVariation originalContactCoefficients
      (direction (heightSolution x)) (heightContact x k) (velocity x k) := by
  simp only [movingValue, originalContactCoefficients_eq, contactJetValueVariation,
    contactJetPolynomial, value, first_eq_contactJetMoment, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem movingWeight_eq_contactJetWeight (x : Fin 3 → ℂ) (k : Fin 4) (j : Fin 10) :
    movingWeight x k j = contactJetWeight (velocity x k) j :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem rowValue_eq_factor (row : Fin 5) (j : Fin 10) (c : ℂ) :
    rowValue row j c = contactJetRowFactor row j * c := by
  fin_cases row <;> simp [rowValue, contactJetRowFactor]

private theorem selectPart_eq_factor (b : Bool) (c : ℂ) :
    selectPart b c = ((if b then I else 1) * c).re := by
  cases b <;> simp [selectPart, Complex.mul_re]

/-- The derivative entry enclosed by the numerical certificate, for a
contact with the certified velocity and the corrected coefficient direction. -/
theorem movingJetEntry_hasDerivAt (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5) (c : Bool × Fin 10)
    {a : ℝ → Fin 10 → ℂ} {θ : ℝ → Fin 3 → ℝ}
    (ha0 : a 0 = originalContactCoefficients)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (direction (heightSolution x) j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun t => θ t i) (velocity x r.1 i) 0) :
    HasDerivAt
      (fun t => movingPeakJetEntry
        (contactJetPolynomial (a t) (movingContact (heightContact x r.1) θ t))
        (contactJetMonomial (movingContact (heightContact x r.1) θ t) c.2) r.2 c.1 c.2)
      (movingJetEntry x r c) 0 := by
  have hmul (q r w : ℂ) : (q * r) * I * w = (I * w) * (q * r) := by ring
  have hd := movingPeakJetEntry_hasDerivAt (heightContact x r.1) ha hzero hθ r.2 c.1 c.2
  rw [hmul] at hd
  simpa only [ha0, originalContactPolynomial_eq, movingJetEntry, movingJetCore, jetCore,
    movingValue_eq_contactJetValueVariation, movingWeight_eq_contactJetWeight,
    rowValue_eq_factor, selectPart_eq_factor, mul_assoc] using hd

/-- The same replay entry is the derivative on any stationary branch
with the specified first-order coefficient correction. -/
theorem stationaryJetEntry_hasDerivAt {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses S t) (r : Fin 4 × Fin 5) (c : Bool × Fin 10)
    {a : ℝ → Fin 10 → ℂ} {θ : ℝ → Fin 3 → ℝ} {ξ : Fin 3 → ℝ}
    (ha0 : a 0 = originalContactCoefficients)
    (ha : ∀ j, HasDerivAt (fun u => a u j) (direction (heightSolution (canonicalPoint t)) j) 0)
    (hzero : θ 0 = 0) (hθ : ∀ i, HasDerivAt (fun u => θ u i) (ξ i) 0)
    (hs : ∀ i, ∀ᶠ u in 𝓝 (0 : ℝ),
      2 * (conj (contactJetPolynomial (a u) (movingContact (heightContact (canonicalPoint t) r.1) θ u)) *
        (I * contactJetMoment (a u) (movingContact (heightContact (canonicalPoint t) r.1) θ u) i)).re = 0) :
    HasDerivAt (fun u => movingPeakJetEntry
      (contactJetPolynomial (a u) (movingContact (heightContact (canonicalPoint t) r.1) θ u))
      (contactJetMonomial (movingContact (heightContact (canonicalPoint t) r.1) θ u) c.2)
      r.2 c.1 c.2)
      (movingJetEntry (canonicalPoint t) r c) 0 := by
  have h := stationaryContact_velocity_eq (canonicalPoint t) r.1 ha0 ha hzero hθ hs
    (certifiedAngularHessian_det_isUnit ht r.1)
  exact movingJetEntry_hasDerivAt _ r c ha0 ha hzero (h ▸ hθ)

noncomputable def correctedCoefficientPath (x : Fin 3 → ℂ) (t : ℝ) (j : Fin 10) : ℂ :=
  originalContactCoefficients j + (t : ℂ) * direction (heightSolution x) j

noncomputable def contactAnglePath (x : Fin 3 → ℂ) (k : Fin 4) (t : ℝ) (i : Fin 3) : ℝ :=
  t * velocity x k i

noncomputable def correctedJetEntryPath (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5)
    (c : Bool × Fin 10) (t : ℝ) : ℝ :=
  let z := movingContact (heightContact x r.1) (contactAnglePath x r.1) t
  movingPeakJetEntry (contactJetPolynomial (correctedCoefficientPath x t) z)
    (contactJetMonomial z c.2) r.2 c.1 c.2

theorem correctedJetEntryPath_derivative (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5)
    (c : Bool × Fin 10) :
    HasDerivAt (correctedJetEntryPath x r c) (movingJetEntry x r c) 0 := by
  apply movingJetEntry_hasDerivAt x r c
  · funext j; simp [correctedCoefficientPath]
  · intro j
    have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    simpa only [correctedCoefficientPath, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
      using (h.mul_const (direction (heightSolution x) j)).const_add (originalContactCoefficients j)
  · funext i; simp [contactAnglePath]
  · intro i
    simpa [contactAnglePath] using (hasDerivAt_id (0 : ℝ)).mul_const (velocity x r.1 i)


theorem correctedJetEntryPath_zero (x : Fin 3 → ℂ) (r : Fin 4 × Fin 5)
    (c : Bool × Fin 10) : correctedJetEntryPath x r c 0 = jetEntry x r c := by
  have hz : movingContact (heightContact x r.1) (contactAnglePath x r.1) 0 =
      heightContact x r.1 := by
    funext i; simp [movingContact, contactAnglePath]
  have ha : correctedCoefficientPath x 0 = originalContactCoefficients := by
    funext j; simp [correctedCoefficientPath]
  rw [correctedJetEntryPath, hz, ha, originalContactPolynomial_eq, movingPeakJetEntry_at_base]
  rfl

noncomputable def blockAPath (x : Fin 3 → ℂ) (t : ℝ) : Matrix (Fin 18) (Fin 18) ℝ :=
  fun i j => correctedJetEntryPath x (jetMinorRows i) (jetMinorColumns j) t

theorem blockAPath_hasDerivAt (x : Fin 3 → ℂ) (i : Fin 18) (j : Fin 18) :
    HasDerivAt (fun t => blockAPath x t i j) (dA x i j) 0 :=
  correctedJetEntryPath_derivative x (jetMinorRows i) (jetMinorColumns j)

noncomputable def blockBPath (x : Fin 3 → ℂ) (t : ℝ) : Matrix (Fin 18) (Fin 2) ℝ :=
  fun i j => correctedJetEntryPath x (jetMinorRows i) (remainingColumn j) t

theorem blockBPath_hasDerivAt (x : Fin 3 → ℂ) (i : Fin 18) (j : Fin 2) :
    HasDerivAt (fun t => blockBPath x t i j) (dB x i j) 0 :=
  correctedJetEntryPath_derivative x (jetMinorRows i) (remainingColumn j)

noncomputable def blockCPath (x : Fin 3 → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 18) ℝ :=
  fun i j => correctedJetEntryPath x (remainingRow i) (jetMinorColumns j) t

theorem blockCPath_hasDerivAt (x : Fin 3 → ℂ) (i : Fin 2) (j : Fin 18) :
    HasDerivAt (fun t => blockCPath x t i j) (dC x i j) 0 :=
  correctedJetEntryPath_derivative x (remainingRow i) (jetMinorColumns j)

noncomputable def blockDPath (x : Fin 3 → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => correctedJetEntryPath x (remainingRow i) (remainingColumn j) t

theorem blockDPath_hasDerivAt (x : Fin 3 → ℂ) (i : Fin 2) (j : Fin 2) :
    HasDerivAt (fun t => blockDPath x t i j) (dD x i j) 0 :=
  correctedJetEntryPath_derivative x (remainingRow i) (remainingColumn j)


theorem blockAPath_zero (t : Fin 3 → ℝ) :
    blockAPath (canonicalPoint t) 0 = selectedJetMinor t := by
  ext i j
  change correctedJetEntryPath (canonicalPoint t) (jetMinorRows i) (jetMinorColumns j) 0 = _
  rw [show selectedJetMinor t i j = (jetMinorEntryExpr i j).eval t from rfl]
  rw [jetMinorEntryExpr, peakJetEntryExpr_eq_moving, correctedJetEntryPath_zero,
    movingPeakJetEntry_at_base]
  rfl

theorem blockBPath_zero (x : Fin 3 → ℂ) : blockBPath x 0 = B x := by
  ext i j
  exact correctedJetEntryPath_zero x (jetMinorRows i) (remainingColumn j)

theorem blockCPath_zero (x : Fin 3 → ℂ) : blockCPath x 0 = C x := by
  ext i j
  exact correctedJetEntryPath_zero x (remainingRow i) (jetMinorColumns j)

/-- The block obtained by constant shears of the four differentiated jet
blocks is the same matrix whose determinant the replay encloses. -/
theorem originalSchurDerivative_eq_sheared (t : Fin 3 → ℝ) :
    let x := canonicalPoint t
    let X := (selectedJetMinor t)⁻¹
    Matrix.toBlocks₂₂
      (Matrix.fromBlocks (1 : Matrix (Fin 18) (Fin 18) ℝ) (0 : Matrix (Fin 18) (Fin 2) ℝ)
          (-(C x * X)) (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.fromBlocks (dA x) (dB x) (dC x) (dD x) *
        Matrix.fromBlocks (1 : Matrix (Fin 18) (Fin 18) ℝ) (-(X * B x))
          (0 : Matrix (Fin 2) (Fin 18) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      originalSchurDerivative t := by
  dsimp only
  rw [lowerRight_sheared_variation]
  simp only [originalSchurDerivative, Matrix.mul_assoc]

end Tridisk.FreeCoordinate.SchurDerivativeReplay
