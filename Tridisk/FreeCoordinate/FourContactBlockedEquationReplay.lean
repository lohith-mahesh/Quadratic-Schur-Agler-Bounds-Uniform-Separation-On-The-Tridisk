import Tridisk.FreeCoordinate.FourContactExactRows0
import Tridisk.FreeCoordinate.FourContactExactRows1
import Tridisk.FreeCoordinate.FourContactExactRows2
import Tridisk.FreeCoordinate.FourContactExactRows3

/-! Each group of five large rational jet equations is checked separately,
so the kernel can discard reductions between contacts. -/

namespace Tridisk.FreeCoordinate.FourContact

open scoped BigOperators

theorem exactJetEquation (i : Fin 20) :
    ∑ j, exactJetEntry i j * scaledCoefficient j = coefficientDenominator * exactJetTarget i := by
  have hBlocks (i : Fin 4) : exactJetBlockCheck i = true := by
    fin_cases i
    · exact exactJetBlock_accepted0
    · exact exactJetBlock_accepted1
    · exact exactJetBlock_accepted2
    · exact exactJetBlock_accepted3
  let j : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  have hAll := hBlocks (contactOfRow i)
  unfold exactJetBlockCheck at hAll
  have h := List.all_eq_true.mp hAll j (List.mem_finRange j)
  change exactRowCheck (rowOfJetBlock (contactOfRow i) j) = true at h
  rw [rowInJetBlock i] at h
  rw [← finRange_sum]
  exact of_decide_eq_true h

end Tridisk.FreeCoordinate.FourContact
