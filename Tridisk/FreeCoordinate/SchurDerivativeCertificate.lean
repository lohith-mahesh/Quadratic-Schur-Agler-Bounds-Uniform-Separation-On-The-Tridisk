import Tridisk.FreeCoordinate.SchurDerivativeConnection
import Tridisk.FreeCoordinate.SchurDerivativeReplay
import Tridisk.FreeCoordinate.SchurVelocityIdentities
import Tridisk.FreeCoordinate.SchurEntryDerivative
import Tridisk.FreeCoordinate.JetMinorDeterminant
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix

/-! The original Appendix B.2 complementary derivative, with the
matrix-inverse derivative and all four entry enclosures checked in Lean. -/

namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open SchurJetEnclosures SchurEntryDerivative
open Filter Complex SchurVelocity
open scoped Matrix Topology ComplexConjugate

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The derivative depends only on the stated first-order coefficient and
angular data, not on the choice of higher-order parametrization. -/
theorem hasDerivAt_originalSchur_of_firstOrder {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ))
    (a : ℝ → Matrix (Fin 18) (Fin 18) ℝ)
    (b : ℝ → Matrix (Fin 18) (Fin 2) ℝ)
    (c : ℝ → Matrix (Fin 2) (Fin 18) ℝ)
    (d : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (ha0 : a 0 = selectedJetMinor t)
    (hb0 : b 0 = B (canonicalPoint t)) (hc0 : c 0 = C (canonicalPoint t))
    (ha : EntryDeriv a (dA (canonicalPoint t)))
    (hb : EntryDeriv b (dB (canonicalPoint t)))
    (hc : EntryDeriv c (dC (canonicalPoint t)))
    (hd : EntryDeriv d (dD (canonicalPoint t))) :
    HasDerivAt (fun u => d u - c u * (a u)⁻¹ * b u)
      (originalSchurDerivative t) 0 := by
  have hA : (a 0).det ≠ 0 := by
    rw [ha0]
    exact ((by norm_num : (0 : ℝ) < 737/10000).trans
      (selectedJetMinor_determinant_interval ht).1).ne'
  have h := schur ha hb hc hd hA
  rw [ha0, hb0, hc0] at h
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  exact h i

noncomputable def stationaryFamilyJet (x : Fin 3 → ℂ)
    (a : ℝ → Fin 10 → ℂ) (θ : Fin 4 → ℝ → Fin 3 → ℝ) (u : ℝ) :
    Matrix (Fin 4 × Fin 5) (Bool × Fin 10) ℝ := fun r c =>
  let z := movingContact (heightContact x r.1) (θ r.1) u
  movingPeakJetEntry (contactJetPolynomial (a u) z) (contactJetMonomial z c.2) r.2 c.1 c.2

noncomputable def familyA (x : Fin 3 → ℂ) (a : ℝ → Fin 10 → ℂ)
    (θ : Fin 4 → ℝ → Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 18) (Fin 18) ℝ :=
  (stationaryFamilyJet x a θ u).submatrix jetMinorRows jetMinorColumns

noncomputable def familyB (x : Fin 3 → ℂ) (a : ℝ → Fin 10 → ℂ)
    (θ : Fin 4 → ℝ → Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 18) (Fin 2) ℝ :=
  (stationaryFamilyJet x a θ u).submatrix jetMinorRows remainingColumn

noncomputable def familyC (x : Fin 3 → ℂ) (a : ℝ → Fin 10 → ℂ)
    (θ : Fin 4 → ℝ → Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 18) ℝ :=
  (stationaryFamilyJet x a θ u).submatrix remainingRow jetMinorColumns

noncomputable def familyD (x : Fin 3 → ℂ) (a : ℝ → Fin 10 → ℂ)
    (θ : Fin 4 → ℝ → Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (stationaryFamilyJet x a θ u).submatrix remainingRow remainingColumn

set_option maxRecDepth 10000 in
/-- A stationary contact family with the selected equal-height tangent
has the same complementary derivative as the explicit first-order path. -/
theorem originalComplementarySchur_of_stationaryPath {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ))
    (a : ℝ → Fin 10 → ℂ) (θ : Fin 4 → ℝ → Fin 3 → ℝ)
    (ξ : Fin 4 → Fin 3 → ℝ)
    (ha0 : a 0 = originalContactCoefficients)
    (ha : ∀ j, HasDerivAt (fun u => a u j) (direction (heightSolution (canonicalPoint t)) j) 0)
    (hθ0 : ∀ k, θ k 0 = 0)
    (hθ : ∀ k i, HasDerivAt (fun u => θ k u i) (ξ k i) 0)
    (hs : ∀ k i, ∀ᶠ u in 𝓝 (0 : ℝ),
      2 * (conj (contactJetPolynomial (a u) (movingContact (heightContact (canonicalPoint t) k) (θ k) u)) *
        (Complex.I * contactJetMoment (a u) (movingContact (heightContact (canonicalPoint t) k) (θ k) u) i)).re = 0) :
    HasDerivAt (fun u => familyD (canonicalPoint t) a θ u - familyC (canonicalPoint t) a θ u * (familyA (canonicalPoint t) a θ u)⁻¹ * familyB (canonicalPoint t) a θ u)
      (originalSchurDerivative t) 0 := by
  have hJ (r : Fin 4 × Fin 5) (c : Bool × Fin 10) :
      stationaryFamilyJet (canonicalPoint t) a θ 0 r c = jetEntry (canonicalPoint t) r c := by
    have hz : movingContact (heightContact (canonicalPoint t) r.1) (θ r.1) 0 = heightContact (canonicalPoint t) r.1 := by
      funext i
      simp [movingContact,hθ0]
    rw [stationaryFamilyJet,ha0,hz,originalContactPolynomial_eq,movingPeakJetEntry_at_base]
    rfl
  have hj (r : Fin 4 × Fin 5) (c : Bool × Fin 10) :
      HasDerivAt (fun u => stationaryFamilyJet (canonicalPoint t) a θ u r c) (movingJetEntry (canonicalPoint t) r c) 0 :=
    stationaryJetEntry_hasDerivAt (peakTinyInJetMinorBox t ht) r c ha0 ha
      (hθ0 r.1) (hθ r.1) (hs r.1)
  have hA0 : familyA (canonicalPoint t) a θ 0 = selectedJetMinor t := by
    rw [← blockAPath_zero t]
    ext i j
    exact (hJ _ _).trans (correctedJetEntryPath_zero _ _ _).symm
  have hB0 : familyB (canonicalPoint t) a θ 0 = B (canonicalPoint t) := by ext i j; exact hJ _ _
  have hC0 : familyC (canonicalPoint t) a θ 0 = C (canonicalPoint t) := by ext i j; exact hJ _ _
  have hA : EntryDeriv (familyA (canonicalPoint t) a θ) (dA (canonicalPoint t)) := fun i j => hj (jetMinorRows i) (jetMinorColumns j)
  have hB : EntryDeriv (familyB (canonicalPoint t) a θ) (dB (canonicalPoint t)) := fun i j => hj (jetMinorRows i) (remainingColumn j)
  have hC : EntryDeriv (familyC (canonicalPoint t) a θ) (dC (canonicalPoint t)) := fun i j => hj (remainingRow i) (jetMinorColumns j)
  have hD : EntryDeriv (familyD (canonicalPoint t) a θ) (dD (canonicalPoint t)) := fun i j => hj (remainingRow i) (remainingColumn j)
  exact hasDerivAt_originalSchur_of_firstOrder ht (familyA (canonicalPoint t) a θ) (familyB (canonicalPoint t) a θ)
    (familyC (canonicalPoint t) a θ) (familyD (canonicalPoint t) a θ) hA0 hB0 hC0 hA hB hC hD

/-- In the original Cayley chart, the actual Schur block of the
first-order-corrected jet path has derivative with determinant in
the interval stated in Appendix B.2. -/
theorem originalComplementarySchur_certificate {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ)) :
    let x := canonicalPoint t
    HasDerivAt (fun u => blockDPath x u - blockCPath x u * (blockAPath x u)⁻¹ * blockBPath x u)
      (originalSchurDerivative t) 0 ∧
    -(372/100 : ℝ) < (originalSchurDerivative t).det ∧
      (originalSchurDerivative t).det < -(371/100 : ℝ) := by
  refine ⟨?_, originalSchurDerivative_det_interval ht⟩
  exact hasDerivAt_originalSchur_of_firstOrder ht _ _ _ _
    (blockAPath_zero t) (blockBPath_zero _) (blockCPath_zero _)
    (blockAPath_hasDerivAt _) (blockBPath_hasDerivAt _)
    (blockCPath_hasDerivAt _) (blockDPath_hasDerivAt _)

end Tridisk.FreeCoordinate.SchurDerivativeReplay
