import Tridisk.Certificates.PinnedSliceReplayBlock32
import Tridisk.Certificates.PinnedSliceReplayBlock33
import Tridisk.Certificates.PinnedSliceReplayBlock34
import Tridisk.Certificates.PinnedSliceReplayBlock35
import Tridisk.Certificates.PinnedSliceReplayBlock36
import Tridisk.Certificates.PinnedSliceReplayBlock37

/-! Combine the independently verified blocks 32 through 37. -/

namespace Tridisk.Certificates

private theorem cases6 (P : Fin 6 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

attribute [local irreducible] pinnedSliceReplayBlockCheck

theorem pinnedSliceReplayBlocks04_checked (k : Fin 6) :
    pinnedSliceReplayBlockCheck ⟨32+k.val, by omega⟩ = true := by
  exact cases6 (fun j => pinnedSliceReplayBlockCheck ⟨32+j.val, by omega⟩ = true)
    pinnedSliceReplayBlock32_checked pinnedSliceReplayBlock33_checked pinnedSliceReplayBlock34_checked pinnedSliceReplayBlock35_checked pinnedSliceReplayBlock36_checked pinnedSliceReplayBlock37_checked
    k

end Tridisk.Certificates
