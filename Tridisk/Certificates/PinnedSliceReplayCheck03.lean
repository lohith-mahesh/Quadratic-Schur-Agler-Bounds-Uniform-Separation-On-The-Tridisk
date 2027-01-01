import Tridisk.Certificates.PinnedSliceReplayBlock24
import Tridisk.Certificates.PinnedSliceReplayBlock25
import Tridisk.Certificates.PinnedSliceReplayBlock26
import Tridisk.Certificates.PinnedSliceReplayBlock27
import Tridisk.Certificates.PinnedSliceReplayBlock28
import Tridisk.Certificates.PinnedSliceReplayBlock29
import Tridisk.Certificates.PinnedSliceReplayBlock30
import Tridisk.Certificates.PinnedSliceReplayBlock31

/-! Combine the independently verified blocks 24 through 31. -/

namespace Tridisk.Certificates

private theorem cases8 (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

attribute [local irreducible] pinnedSliceReplayBlockCheck

theorem pinnedSliceReplayBlocks03_checked (k : Fin 8) :
    pinnedSliceReplayBlockCheck ⟨24+k.val, by omega⟩ = true := by
  exact cases8 (fun j => pinnedSliceReplayBlockCheck ⟨24+j.val, by omega⟩ = true)
    pinnedSliceReplayBlock24_checked pinnedSliceReplayBlock25_checked pinnedSliceReplayBlock26_checked pinnedSliceReplayBlock27_checked pinnedSliceReplayBlock28_checked pinnedSliceReplayBlock29_checked pinnedSliceReplayBlock30_checked pinnedSliceReplayBlock31_checked
    k

end Tridisk.Certificates
