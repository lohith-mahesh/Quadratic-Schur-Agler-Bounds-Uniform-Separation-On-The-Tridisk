import Tridisk.FreeCoordinate.FourContactGeometrySupport

/-! Semantic conclusions obtained by applying the generic jet identities
to the checked exact value equations and rank certificate. -/

namespace Tridisk.FreeCoordinate.FourContact

attribute [local irreducible] exactJetMatrix exactCoefficient

private theorem witnessJetEquations : ExactJetEquations := by
  intro i
  exact exactJetEquation i

theorem exact_angular_stationarity (s : Fin 4) (d : Fin 3) :
    angularJet exactCoefficient s d = 0 :=
  exact_angular_stationarity_of_jet witnessJetEquations s d

theorem jets_injective : Function.Injective (fun c : Fin 20 → ℝ =>
    (fun s => evalQuadratic c (pointValue s), fun s d => angularJet c s d)) :=
  jets_injective_of_matrix exactJetMatrix_mulVec_injective

end Tridisk.FreeCoordinate.FourContact
