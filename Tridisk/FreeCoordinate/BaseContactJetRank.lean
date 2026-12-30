import Tridisk.FreeCoordinate.JetMinorDeterminant
import Tridisk.FreeCoordinate.ContactJetSymmetryRank
import Tridisk.FreeCoordinate.FourContactOrbit
import Tridisk.FreeCoordinate.CanonicalFourMaxima

/-! The selected minor gives a lower rank bound for the actual five-jet
map at the original symmetric base, complementing its symmetry bound. -/

namespace Tridisk.FreeCoordinate

open Finset
open scoped Matrix

private def jetBasis (b : Bool) (j : Fin 10) : JetCoefficients :=
  if b then (0, Pi.single j 1) else (Pi.single j 1, 0)

private theorem fourContactJet_basis (x : Fin 3 → ℂ) (k : Fin 4) (r : Fin 5)
    (b : Bool) (j : Fin 10) :
    fourContactJetMap x (jetBasis b j) k r =
      let v := peakJetRow (heightContact x k) r j
      if b then -v.im else v.re := by
  classical
  rw [fourContactJetMap_apply]
  cases b <;> simp [jetBasis, Pi.single_apply, mul_ite, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.sum_neg_distrib]

private noncomputable def placeJetColumns : (Fin 18 → ℝ) →ₗ[ℝ] JetCoefficients :=
  ∑ i, (LinearMap.proj i).smulRight (jetBasis (jetMinorColumns i).1 (jetMinorColumns i).2)

private theorem selectedJetMinor_mulVec_eq (t : Fin 3 → ℝ) (v : Fin 18 → ℝ) (i : Fin 18) :
    fourContactJetMap (fun k => chart (peakRotation 2 k) (t k)) (placeJetColumns v)
      (jetMinorRows i).1 (jetMinorRows i).2 = (selectedJetMinor t *ᵥ v) i := by
  simp only [placeJetColumns, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [fourContactJet_basis, selectedJetMinor, jetMinorEntryExpr, peakJetEntryExpr_evals]
  ring

theorem baseJetMap_rank_eighteen (t : Fin 3 → ℝ)
    (ht : ∀ i, |t i - peakRationalCenter i| < 1 / (10^55 : ℝ)) :
    Module.finrank ℝ (LinearMap.range
      (fourContactJetMap (fun k => chart (peakRotation 2 k) (t k)))) = 18 := by
  let J := fourContactJetMap (fun k => chart (peakRotation 2 k) (t k))
  let Q := J.rangeRestrict.comp placeJetColumns
  have hQ : Function.Injective Q := by
    intro v w h
    apply selectedJetMinor_certified ht
    funext i
    change (selectedJetMinor t *ᵥ v) i = (selectedJetMinor t *ᵥ w) i
    rw [← selectedJetMinor_mulVec_eq, ← selectedJetMinor_mulVec_eq]
    exact congrArg (fun y : LinearMap.range J => y.val (jetMinorRows i).1 (jetMinorRows i).2) h
  apply le_antisymm (fourContactJetMap_finrank_le_eighteen _)
  simpa using LinearMap.finrank_le_finrank_of_injective hQ

theorem originalBase_contact_jet_certificate :
    ∃ t : Fin 3 → ℝ, IsPinnedMaximum (chart 2 (t 0)) (chart 2 (t 1)) (chart 0 (t 2)) ∧
      Module.finrank ℝ (LinearMap.range
        (fourContactJetMap (fun k => chart (peakRotation 2 k) (t k)))) = 18 ∧
      (737 : ℝ) / 10000 < (selectedJetMinor t).det ∧
        (selectedJetMinor t).det < (739 : ℝ) / 10000 := by
  obtain ⟨t, hb, hm⟩ := canonicalPinnedMaximum_of_certified fourContactCanonicalWitness
  have ht := canonicalPinnedMaximum_tiny hb hm
  exact ⟨t, hm, baseJetMap_rank_eighteen t ht, selectedJetMinor_determinant_interval ht⟩

end Tridisk.FreeCoordinate
