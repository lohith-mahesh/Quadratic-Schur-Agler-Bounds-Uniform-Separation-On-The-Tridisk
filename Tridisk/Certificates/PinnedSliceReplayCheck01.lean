import Tridisk.Certificates.PinnedSliceReplayStructure

/-! Exact structural checking of replay blocks 8 to 15. -/

namespace Tridisk.Certificates

private theorem cases8 (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem pinnedSliceReplayBlocks01_checked (k : Fin 8) :
    pinnedSliceReplayBlockCheck ⟨8+k.val, by omega⟩ = true := by
  suffices h : ∀ t : Fin 8,
      pinnedSliceReplayBlockCheck ⟨8+t.val, by omega⟩ = true from h k
  apply cases8
  all_goals decide +kernel

end Tridisk.Certificates
