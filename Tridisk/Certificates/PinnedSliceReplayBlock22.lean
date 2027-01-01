import Tridisk.Certificates.PinnedSliceReplayCached

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe110_checked : pinnedSliceReplayStripeCheck 110 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe111_checked : pinnedSliceReplayStripeCheck 111 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe112_checked : pinnedSliceReplayStripeCheck 112 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe113_checked : pinnedSliceReplayStripeCheck 113 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe114_checked : pinnedSliceReplayStripeCheck 114 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock22_checked : pinnedSliceReplayBlockCheck 22 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨22*5+j.val, by omega⟩ = true)
    stripe110_checked stripe111_checked stripe112_checked stripe113_checked stripe114_checked i

end Tridisk.Certificates
