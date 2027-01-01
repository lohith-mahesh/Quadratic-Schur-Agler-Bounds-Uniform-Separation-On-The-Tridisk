import Tridisk.Certificates.PinnedSliceReplayStructure

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe080_checked : pinnedSliceReplayStripeCheck 80 = true := by
  decide +kernel

private theorem stripe081_checked : pinnedSliceReplayStripeCheck 81 = true := by
  decide +kernel

private theorem stripe082_checked : pinnedSliceReplayStripeCheck 82 = true := by
  decide +kernel

private theorem stripe083_checked : pinnedSliceReplayStripeCheck 83 = true := by
  decide +kernel

private theorem stripe084_checked : pinnedSliceReplayStripeCheck 84 = true := by
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock16_checked : pinnedSliceReplayBlockCheck 16 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨16*5+j.val, by omega⟩ = true)
    stripe080_checked stripe081_checked stripe082_checked stripe083_checked stripe084_checked i

end Tridisk.Certificates
