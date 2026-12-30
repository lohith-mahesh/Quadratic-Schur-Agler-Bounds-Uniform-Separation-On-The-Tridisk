import Tridisk.FreeCoordinate.FourContactListArithmetic

namespace Tridisk.FreeCoordinate.FourContact

open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem raw_entry_accept :
    ((List.finRange 20).all fun i => (List.finRange 20).all fun j => modEntryCheck i j) = true := by
  decide +kernel

theorem jet_matrix_modular : exactJetMatrix.map (Int.castRingHom (ZMod 103)) = modularMatrix := by
  ext i j
  have h := List.all_eq_true.mp (List.all_eq_true.mp raw_entry_accept i (List.mem_finRange i))
    j (List.mem_finRange j)
  exact of_decide_eq_true h

end Tridisk.FreeCoordinate.FourContact
