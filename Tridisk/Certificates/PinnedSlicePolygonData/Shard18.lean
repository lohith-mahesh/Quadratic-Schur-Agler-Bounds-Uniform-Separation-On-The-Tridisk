import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard18Part07

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard18 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard18Part00 ++
  pinnedPolygonDataShard18Part01 ++
  pinnedPolygonDataShard18Part02 ++
  pinnedPolygonDataShard18Part03 ++
  pinnedPolygonDataShard18Part04 ++
  pinnedPolygonDataShard18Part05 ++
  pinnedPolygonDataShard18Part06 ++
  pinnedPolygonDataShard18Part07

end Tridisk.Certificates
