import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part07
import Tridisk.Certificates.PinnedSlicePolygonData.Shard19Part08

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard19 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard19Part00 ++
  pinnedPolygonDataShard19Part01 ++
  pinnedPolygonDataShard19Part02 ++
  pinnedPolygonDataShard19Part03 ++
  pinnedPolygonDataShard19Part04 ++
  pinnedPolygonDataShard19Part05 ++
  pinnedPolygonDataShard19Part06 ++
  pinnedPolygonDataShard19Part07 ++
  pinnedPolygonDataShard19Part08

end Tridisk.Certificates
