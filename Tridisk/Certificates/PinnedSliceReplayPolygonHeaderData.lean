import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard00
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard01
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard02
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard03
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard04
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard05
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard06
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard07
import Tridisk.Certificates.PinnedSliceReplayPolygonHeaderData.Shard08

namespace Tridisk.Certificates

private theorem allReplayPolygonBlocks (i : Fin 68) :
    pinnedSliceReplayCheckBlock pinnedSliceReplayPolygonHeaderOK (40 * i.val) 40 = true := by
  fin_cases i
  · exact pinnedSliceReplayPolygonClosed_00
  · exact pinnedSliceReplayPolygonClosed_01
  · exact pinnedSliceReplayPolygonClosed_02
  · exact pinnedSliceReplayPolygonClosed_03
  · exact pinnedSliceReplayPolygonClosed_04
  · exact pinnedSliceReplayPolygonClosed_05
  · exact pinnedSliceReplayPolygonClosed_06
  · exact pinnedSliceReplayPolygonClosed_07
  · exact pinnedSliceReplayPolygonClosed_08
  · exact pinnedSliceReplayPolygonClosed_09
  · exact pinnedSliceReplayPolygonClosed_10
  · exact pinnedSliceReplayPolygonClosed_11
  · exact pinnedSliceReplayPolygonClosed_12
  · exact pinnedSliceReplayPolygonClosed_13
  · exact pinnedSliceReplayPolygonClosed_14
  · exact pinnedSliceReplayPolygonClosed_15
  · exact pinnedSliceReplayPolygonClosed_16
  · exact pinnedSliceReplayPolygonClosed_17
  · exact pinnedSliceReplayPolygonClosed_18
  · exact pinnedSliceReplayPolygonClosed_19
  · exact pinnedSliceReplayPolygonClosed_20
  · exact pinnedSliceReplayPolygonClosed_21
  · exact pinnedSliceReplayPolygonClosed_22
  · exact pinnedSliceReplayPolygonClosed_23
  · exact pinnedSliceReplayPolygonClosed_24
  · exact pinnedSliceReplayPolygonClosed_25
  · exact pinnedSliceReplayPolygonClosed_26
  · exact pinnedSliceReplayPolygonClosed_27
  · exact pinnedSliceReplayPolygonClosed_28
  · exact pinnedSliceReplayPolygonClosed_29
  · exact pinnedSliceReplayPolygonClosed_30
  · exact pinnedSliceReplayPolygonClosed_31
  · exact pinnedSliceReplayPolygonClosed_32
  · exact pinnedSliceReplayPolygonClosed_33
  · exact pinnedSliceReplayPolygonClosed_34
  · exact pinnedSliceReplayPolygonClosed_35
  · exact pinnedSliceReplayPolygonClosed_36
  · exact pinnedSliceReplayPolygonClosed_37
  · exact pinnedSliceReplayPolygonClosed_38
  · exact pinnedSliceReplayPolygonClosed_39
  · exact pinnedSliceReplayPolygonClosed_40
  · exact pinnedSliceReplayPolygonClosed_41
  · exact pinnedSliceReplayPolygonClosed_42
  · exact pinnedSliceReplayPolygonClosed_43
  · exact pinnedSliceReplayPolygonClosed_44
  · exact pinnedSliceReplayPolygonClosed_45
  · exact pinnedSliceReplayPolygonClosed_46
  · exact pinnedSliceReplayPolygonClosed_47
  · exact pinnedSliceReplayPolygonClosed_48
  · exact pinnedSliceReplayPolygonClosed_49
  · exact pinnedSliceReplayPolygonClosed_50
  · exact pinnedSliceReplayPolygonClosed_51
  · exact pinnedSliceReplayPolygonClosed_52
  · exact pinnedSliceReplayPolygonClosed_53
  · exact pinnedSliceReplayPolygonClosed_54
  · exact pinnedSliceReplayPolygonClosed_55
  · exact pinnedSliceReplayPolygonClosed_56
  · exact pinnedSliceReplayPolygonClosed_57
  · exact pinnedSliceReplayPolygonClosed_58
  · exact pinnedSliceReplayPolygonClosed_59
  · exact pinnedSliceReplayPolygonClosed_60
  · exact pinnedSliceReplayPolygonClosed_61
  · exact pinnedSliceReplayPolygonClosed_62
  · exact pinnedSliceReplayPolygonClosed_63
  · exact pinnedSliceReplayPolygonClosed_64
  · exact pinnedSliceReplayPolygonClosed_65
  · exact pinnedSliceReplayPolygonClosed_66
  · exact pinnedSliceReplayPolygonClosed_67

/-- Every actual row of this joined table passes its exact checks. -/
theorem pinnedSliceReplayPolygonJoins_checked (i : Fin 2719) : pinnedSliceReplayPolygonHeaderOK i.val = true :=
  pinnedSliceReplayCheckBlocks_sound pinnedSliceReplayPolygonHeaderOK 40 68
    (by decide) allReplayPolygonBlocks i.val (by
      have h := i.isLt
      omega)

end Tridisk.Certificates
