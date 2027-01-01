import Tridisk.Certificates.PinnedSliceReplayBlock16
import Tridisk.Certificates.PinnedSliceReplayBlock17
import Tridisk.Certificates.PinnedSliceReplayBlock18
import Tridisk.Certificates.PinnedSliceReplayBlock19
import Tridisk.Certificates.PinnedSliceReplayBlock20
import Tridisk.Certificates.PinnedSliceReplayBlock21
import Tridisk.Certificates.PinnedSliceReplayBlock22
import Tridisk.Certificates.PinnedSliceReplayBlock23

/-! Combine the independently verified blocks 16 through 23. -/

namespace Tridisk.Certificates

private theorem cases8 (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

attribute [local irreducible] pinnedSliceReplayBlockCheck

theorem pinnedSliceReplayBlocks02_checked (k : Fin 8) :
    pinnedSliceReplayBlockCheck ⟨16+k.val, by omega⟩ = true := by
  exact cases8 (fun j => pinnedSliceReplayBlockCheck ⟨16+j.val, by omega⟩ = true)
    pinnedSliceReplayBlock16_checked pinnedSliceReplayBlock17_checked pinnedSliceReplayBlock18_checked pinnedSliceReplayBlock19_checked pinnedSliceReplayBlock20_checked pinnedSliceReplayBlock21_checked pinnedSliceReplayBlock22_checked pinnedSliceReplayBlock23_checked
    k

end Tridisk.Certificates
