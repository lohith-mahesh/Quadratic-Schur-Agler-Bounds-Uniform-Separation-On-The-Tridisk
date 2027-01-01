import Tridisk.Certificates.PinnedSliceReplayCached

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe095_checked : pinnedSliceReplayStripeCheck 95 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe096_checked : pinnedSliceReplayStripeCheck 96 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe097_checked : pinnedSliceReplayStripeCheck 97 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe098_checked : pinnedSliceReplayStripeCheck 98 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe099_checked : pinnedSliceReplayStripeCheck 99 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock19_checked : pinnedSliceReplayBlockCheck 19 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨19*5+j.val, by omega⟩ = true)
    stripe095_checked stripe096_checked stripe097_checked stripe098_checked stripe099_checked i

end Tridisk.Certificates
