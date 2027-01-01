import Tridisk.Certificates.PinnedSlicePolygonHeaders
import Tridisk.Certificates.PinnedSlicePolygonData.Shard00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard07
import Tridisk.Certificates.PinnedSlicePolygonData.Shard08
import Tridisk.Certificates.PinnedSlicePolygonData.Shard09
import Tridisk.Certificates.PinnedSlicePolygonData.Shard10
import Tridisk.Certificates.PinnedSlicePolygonData.Shard11
import Tridisk.Certificates.PinnedSlicePolygonData.Shard12
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15
import Tridisk.Certificates.PinnedSlicePolygonData.Shard16
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20
import Tridisk.Certificates.PinnedSlicePolygonData.Shard21

/-! Checked polygon certificates indexed by grouped row number and by the
original polygon-only cover leaf order. Adjacent leaves may use a common
outward polygon. Header inequalities connecting old and grouped cells are
verified separately. -/

namespace Tridisk.Certificates

private def polygonShards : Array (Array PinnedPolygonCertificate) := #[
  pinnedPolygonDataShard00,
  pinnedPolygonDataShard01,
  pinnedPolygonDataShard02,
  pinnedPolygonDataShard03,
  pinnedPolygonDataShard04,
  pinnedPolygonDataShard05,
  pinnedPolygonDataShard06,
  pinnedPolygonDataShard07,
  pinnedPolygonDataShard08,
  pinnedPolygonDataShard09,
  pinnedPolygonDataShard10,
  pinnedPolygonDataShard11,
  pinnedPolygonDataShard12,
  pinnedPolygonDataShard13,
  pinnedPolygonDataShard14,
  pinnedPolygonDataShard15,
  pinnedPolygonDataShard16,
  pinnedPolygonDataShard17,
  pinnedPolygonDataShard18,
  pinnedPolygonDataShard19,
  pinnedPolygonDataShard20,
  pinnedPolygonDataShard21]

/-- Every value returned is a kernel-verified polygon, including the default
used outside the grouped range. -/
def pinnedPolygonGroupAt (group : ℕ) : PinnedPolygonCertificate :=
  if group < 341 then
    (polygonShards.getD (group/16) #[]).getD (group%16) pinnedPolygonDataShard00[0]
  else pinnedPolygonDataShard00[0]

/-- Polygon associated to an original B-leaf. Its real chord cap is
`(pinnedPolygonAt i).cap / 100000000`. -/
def pinnedPolygonAt (i : Fin 2719) : PinnedPolygonCertificate :=
  pinnedPolygonGroupAt (pinnedPolygonGroupNumber i)

private def certificateHeader (C : PinnedPolygonCertificate) : PinnedPolygonHeader :=
  ⟨C.polygon,C.cap⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem headers_check :
    ((List.finRange 341).all fun i => decide
      (certificateHeader (pinnedPolygonGroupAt i) = pinnedPolygonHeaderGroupAt i)) = true := by
  decide +kernel

/-- The raw header is the proven polygon geometry and cap projected from its
certificate. This links the small arithmetic header checker to the separate
integer chord-table replay, without projecting any proof terms in that checker. -/
theorem pinnedPolygonHeaderAt_eq (i : Fin 2719) :
    pinnedPolygonHeaderAt i = ⟨(pinnedPolygonAt i).polygon,(pinnedPolygonAt i).cap⟩ := by
  let g := pinnedPolygonGroupNumber i
  by_cases hg : g < 341
  · let j : Fin 341 := ⟨g,hg⟩
    exact (of_decide_eq_true (List.all_eq_true.mp headers_check j (List.mem_finRange j))).symm
  · change pinnedPolygonHeaderGroupAt g = certificateHeader (pinnedPolygonGroupAt g)
    have hheader : pinnedPolygonHeaderGroupAt g = pinnedPolygonHeaderGroupAt 0 := by
      unfold pinnedPolygonHeaderGroupAt
      rw [if_neg hg]
      rfl
    have hout : pinnedPolygonGroupAt g = pinnedPolygonGroupAt 0 := by
      unfold pinnedPolygonGroupAt
      rw [if_neg hg]
      rfl
    rw [hheader,hout]
    exact (of_decide_eq_true
      (List.all_eq_true.mp headers_check (0 : Fin 341) (List.mem_finRange 0))).symm

end Tridisk.Certificates
