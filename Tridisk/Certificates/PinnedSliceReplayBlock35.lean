import Tridisk.Certificates.PinnedSliceReplayCached

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe175_checked : pinnedSliceReplayStripeCheck 175 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe176_checked : pinnedSliceReplayStripeCheck 176 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe177_checked : pinnedSliceReplayStripeCheck 177 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe178_checked : pinnedSliceReplayStripeCheck 178 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe179_checked : pinnedSliceReplayStripeCheck 179 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock35_checked : pinnedSliceReplayBlockCheck 35 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨35*5+j.val, by omega⟩ = true)
    stripe175_checked stripe176_checked stripe177_checked stripe178_checked stripe179_checked i

end Tridisk.Certificates
