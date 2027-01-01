import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part07
import Tridisk.Certificates.PinnedSlicePolygonData.Shard13Part08

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard13 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard13Part00 ++
  pinnedPolygonDataShard13Part01 ++
  pinnedPolygonDataShard13Part02 ++
  pinnedPolygonDataShard13Part03 ++
  pinnedPolygonDataShard13Part04 ++
  pinnedPolygonDataShard13Part05 ++
  pinnedPolygonDataShard13Part06 ++
  pinnedPolygonDataShard13Part07 ++
  pinnedPolygonDataShard13Part08

end Tridisk.Certificates
