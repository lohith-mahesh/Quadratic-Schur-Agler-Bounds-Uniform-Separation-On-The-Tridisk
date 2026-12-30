import Tridisk.FreeCoordinate.FourContactListArithmetic

namespace Tridisk.FreeCoordinate.FourContact

def rowOfJetBlock (i : Fin 4) (j : Fin 5) : Fin 20 := ⟨5 * i.val + j.val, by omega⟩

def exactJetBlockCheck (i : Fin 4) : Bool :=
  (List.finRange 5).all fun j => exactRowCheck (rowOfJetBlock i j)

theorem rowInJetBlock (i : Fin 20) :
    rowOfJetBlock (contactOfRow i) ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ = i := by
  ext
  change 5 * (i.val / 5) + i.val % 5 = i.val
  omega

end Tridisk.FreeCoordinate.FourContact
