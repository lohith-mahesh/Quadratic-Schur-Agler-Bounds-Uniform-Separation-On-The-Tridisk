import Tridisk.Certificates.PinnedSliceReplayCached

/-! Exact structural replay of five initial stripes, proved separately. -/

namespace Tridisk.Certificates
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem stripe130_checked : pinnedSliceReplayStripeCheck 130 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe131_checked : pinnedSliceReplayStripeCheck 131 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe132_checked : pinnedSliceReplayStripeCheck 132 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe133_checked : pinnedSliceReplayStripeCheck 133 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem stripe134_checked : pinnedSliceReplayStripeCheck 134 = true := by
  apply pinnedSliceReplayStripeCheck_of_cached
  decide +kernel

private theorem fiveCases (P : Fin 5 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

attribute [local irreducible] pinnedSliceReplayStripeCheck

theorem pinnedSliceReplayBlock26_checked : pinnedSliceReplayBlockCheck 26 = true := by
  unfold pinnedSliceReplayBlockCheck
  apply List.all_eq_true.mpr
  intro i _
  exact fiveCases (fun j => pinnedSliceReplayStripeCheck ⟨26*5+j.val, by omega⟩ = true)
    stripe130_checked stripe131_checked stripe132_checked stripe133_checked stripe134_checked i

end Tridisk.Certificates
