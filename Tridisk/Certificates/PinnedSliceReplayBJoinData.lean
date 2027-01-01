import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard00
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard01
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard02
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard03
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard04
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard05
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard06
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard07
import Tridisk.Certificates.PinnedSliceReplayBJoinData.Shard08

namespace Tridisk.Certificates

private theorem allReplayBBlocks (i : Fin 68) :
    pinnedSliceReplayCheckBlock pinnedSliceReplayBJoinNat (40 * i.val) 40 = true := by
  fin_cases i
  · exact pinnedSliceReplayBClosed_00
  · exact pinnedSliceReplayBClosed_01
  · exact pinnedSliceReplayBClosed_02
  · exact pinnedSliceReplayBClosed_03
  · exact pinnedSliceReplayBClosed_04
  · exact pinnedSliceReplayBClosed_05
  · exact pinnedSliceReplayBClosed_06
  · exact pinnedSliceReplayBClosed_07
  · exact pinnedSliceReplayBClosed_08
  · exact pinnedSliceReplayBClosed_09
  · exact pinnedSliceReplayBClosed_10
  · exact pinnedSliceReplayBClosed_11
  · exact pinnedSliceReplayBClosed_12
  · exact pinnedSliceReplayBClosed_13
  · exact pinnedSliceReplayBClosed_14
  · exact pinnedSliceReplayBClosed_15
  · exact pinnedSliceReplayBClosed_16
  · exact pinnedSliceReplayBClosed_17
  · exact pinnedSliceReplayBClosed_18
  · exact pinnedSliceReplayBClosed_19
  · exact pinnedSliceReplayBClosed_20
  · exact pinnedSliceReplayBClosed_21
  · exact pinnedSliceReplayBClosed_22
  · exact pinnedSliceReplayBClosed_23
  · exact pinnedSliceReplayBClosed_24
  · exact pinnedSliceReplayBClosed_25
  · exact pinnedSliceReplayBClosed_26
  · exact pinnedSliceReplayBClosed_27
  · exact pinnedSliceReplayBClosed_28
  · exact pinnedSliceReplayBClosed_29
  · exact pinnedSliceReplayBClosed_30
  · exact pinnedSliceReplayBClosed_31
  · exact pinnedSliceReplayBClosed_32
  · exact pinnedSliceReplayBClosed_33
  · exact pinnedSliceReplayBClosed_34
  · exact pinnedSliceReplayBClosed_35
  · exact pinnedSliceReplayBClosed_36
  · exact pinnedSliceReplayBClosed_37
  · exact pinnedSliceReplayBClosed_38
  · exact pinnedSliceReplayBClosed_39
  · exact pinnedSliceReplayBClosed_40
  · exact pinnedSliceReplayBClosed_41
  · exact pinnedSliceReplayBClosed_42
  · exact pinnedSliceReplayBClosed_43
  · exact pinnedSliceReplayBClosed_44
  · exact pinnedSliceReplayBClosed_45
  · exact pinnedSliceReplayBClosed_46
  · exact pinnedSliceReplayBClosed_47
  · exact pinnedSliceReplayBClosed_48
  · exact pinnedSliceReplayBClosed_49
  · exact pinnedSliceReplayBClosed_50
  · exact pinnedSliceReplayBClosed_51
  · exact pinnedSliceReplayBClosed_52
  · exact pinnedSliceReplayBClosed_53
  · exact pinnedSliceReplayBClosed_54
  · exact pinnedSliceReplayBClosed_55
  · exact pinnedSliceReplayBClosed_56
  · exact pinnedSliceReplayBClosed_57
  · exact pinnedSliceReplayBClosed_58
  · exact pinnedSliceReplayBClosed_59
  · exact pinnedSliceReplayBClosed_60
  · exact pinnedSliceReplayBClosed_61
  · exact pinnedSliceReplayBClosed_62
  · exact pinnedSliceReplayBClosed_63
  · exact pinnedSliceReplayBClosed_64
  · exact pinnedSliceReplayBClosed_65
  · exact pinnedSliceReplayBClosed_66
  · exact pinnedSliceReplayBClosed_67

/-- Every actual row of this joined table passes its exact checks. -/
theorem pinnedSliceReplayBJoins_checked (i : Fin 2719) : pinnedSliceReplayBJoinNat i.val = true :=
  pinnedSliceReplayCheckBlocks_sound pinnedSliceReplayBJoinNat 40 68
    (by decide) allReplayBBlocks i.val (by
      have h := i.isLt
      omega)

end Tridisk.Certificates
