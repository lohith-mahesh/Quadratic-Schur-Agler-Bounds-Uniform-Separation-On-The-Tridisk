import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard20Part07

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard20 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard20Part00 ++
  pinnedPolygonDataShard20Part01 ++
  pinnedPolygonDataShard20Part02 ++
  pinnedPolygonDataShard20Part03 ++
  pinnedPolygonDataShard20Part04 ++
  pinnedPolygonDataShard20Part05 ++
  pinnedPolygonDataShard20Part06 ++
  pinnedPolygonDataShard20Part07

end Tridisk.Certificates
