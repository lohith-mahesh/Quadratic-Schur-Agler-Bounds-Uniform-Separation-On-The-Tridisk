import Tridisk.Certificates.PinnedSliceReplayMJoinData.Shard00

namespace Tridisk.Certificates

private theorem allReplayMBlocks (i : Fin 7) :
    pinnedSliceReplayCheckBlock pinnedSliceReplayMJoinNat (40 * i.val) 40 = true := by
  fin_cases i
  · exact pinnedSliceReplayMClosed_00
  · exact pinnedSliceReplayMClosed_01
  · exact pinnedSliceReplayMClosed_02
  · exact pinnedSliceReplayMClosed_03
  · exact pinnedSliceReplayMClosed_04
  · exact pinnedSliceReplayMClosed_05
  · exact pinnedSliceReplayMClosed_06

/-- Every actual row of this joined table passes its exact checks. -/
theorem pinnedSliceReplayMJoins_checked (i : Fin 250) : pinnedSliceReplayMJoinNat i.val = true :=
  pinnedSliceReplayCheckBlocks_sound pinnedSliceReplayMJoinNat 40 7
    (by decide) allReplayMBlocks i.val (by
      have h := i.isLt
      omega)

end Tridisk.Certificates
