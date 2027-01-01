import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard14Part07

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard14 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard14Part00 ++
  pinnedPolygonDataShard14Part01 ++
  pinnedPolygonDataShard14Part02 ++
  pinnedPolygonDataShard14Part03 ++
  pinnedPolygonDataShard14Part04 ++
  pinnedPolygonDataShard14Part05 ++
  pinnedPolygonDataShard14Part06 ++
  pinnedPolygonDataShard14Part07

end Tridisk.Certificates
