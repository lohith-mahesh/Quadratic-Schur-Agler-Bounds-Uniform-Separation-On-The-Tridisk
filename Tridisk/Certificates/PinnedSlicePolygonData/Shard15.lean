import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part07
import Tridisk.Certificates.PinnedSlicePolygonData.Shard15Part08

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard15 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard15Part00 ++
  pinnedPolygonDataShard15Part01 ++
  pinnedPolygonDataShard15Part02 ++
  pinnedPolygonDataShard15Part03 ++
  pinnedPolygonDataShard15Part04 ++
  pinnedPolygonDataShard15Part05 ++
  pinnedPolygonDataShard15Part06 ++
  pinnedPolygonDataShard15Part07 ++
  pinnedPolygonDataShard15Part08

end Tridisk.Certificates
