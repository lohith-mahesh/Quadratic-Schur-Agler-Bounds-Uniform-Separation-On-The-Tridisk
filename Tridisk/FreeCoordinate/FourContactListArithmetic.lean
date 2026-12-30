import Tridisk.FreeCoordinate.FourContactJetData

namespace Tridisk.FreeCoordinate.FourContact

open scoped BigOperators

theorem finRange_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih]
    rfl

end Tridisk.FreeCoordinate.FourContact
