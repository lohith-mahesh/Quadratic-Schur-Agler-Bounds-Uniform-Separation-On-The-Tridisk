import Tridisk.FreeCoordinate.FourContactJetData
import Tridisk.Certificates.CompactFourJetInverse

/-! Link the small standalone inverse certificate to the actual rational jet
matrix’s already checked reduction modulo 103. -/

namespace Tridisk.FreeCoordinate.FourContact

namespace ChartRank
open Tridisk.Certificates.CompactFourJet

def compactAgreement (i j : Fin 20) : Bool :=
  decide (A i j = modularMatrix i j ∧ B i j = modularInverse i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem compactAgreement_accepted :
    ((List.finRange 20).all fun i => (List.finRange 20).all (compactAgreement i)) = true := by
  decide +kernel

theorem compactAgreement_entry (i j : Fin 20) :
    A i j = modularMatrix i j ∧ B i j = modularInverse i j := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp compactAgreement_accepted i (List.mem_finRange i)) j (List.mem_finRange j))

theorem compactA_eq : A = modularMatrix := Matrix.ext fun i j => (compactAgreement_entry i j).1
theorem compactB_eq : B = modularInverse := Matrix.ext fun i j => (compactAgreement_entry i j).2

end ChartRank

theorem modular_rank_witness : modularMatrix * modularInverse = 1 := by
  rw [← ChartRank.compactA_eq, ← ChartRank.compactB_eq]
  exact Certificates.CompactFourJet.certifiedInverse

end Tridisk.FreeCoordinate.FourContact
