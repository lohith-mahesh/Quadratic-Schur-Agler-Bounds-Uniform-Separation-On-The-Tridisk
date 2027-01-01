import Tridisk.Certificates.PinnedSliceReplayHeaders
import Tridisk.Certificates.PinnedSlicePolygonHeaders
import Tridisk.Certificates.PinnedSliceReplayJoin
import Tridisk.Certificates.PinnedSliceNumericalBlocks

/-! Match the exact rectangle parameters against the outward arithmetic
of the small polygon header; no chord or radial row proof is evaluated here. -/

namespace Tridisk.Certificates

def pinnedSliceReplayPolygonHeaderOK (i : ℕ) : Bool :=
  if hi : i < 2719 then
    let R := pinnedSliceReplayLeafHeader ⟨i,hi⟩
    let P := pinnedPolygonHeaderAt ⟨i,hi⟩
    pinnedSlicePolygonHeaderCheck R.box R.beta P.polygon P.cap
  else true

theorem pinnedSliceReplayPolygonHeaderOK_sound (i : Fin 2719)
    (hi : pinnedSliceReplayPolygonHeaderOK i.val = true) :
    pinnedSlicePolygonHeaderCheck (pinnedSliceReplayLeafBox i) (pinnedSliceReplayLeafHeader i).beta
      (pinnedPolygonHeaderAt i).polygon (pinnedPolygonHeaderAt i).cap = true := by
  simpa only [pinnedSliceReplayPolygonHeaderOK,dif_pos i.isLt] using hi

end Tridisk.Certificates
