import Tridisk.Certificates.PinnedSliceReplayCached

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe120_checked : pinnedSliceReplayStripeCheck 120 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe121_checked : pinnedSliceReplayStripeCheck 121 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe122_checked : pinnedSliceReplayStripeCheck 122 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe123_checked : pinnedSliceReplayStripeCheck 123 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe124_checked : pinnedSliceReplayStripeCheck 124 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock24_checked : pinnedSliceReplayBlockCheck 24 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨24*5+j.val, by omega⟩ = true)
    stripe120_checked stripe121_checked stripe122_checked stripe123_checked stripe124_checked i

end Tridisk.Certificates
