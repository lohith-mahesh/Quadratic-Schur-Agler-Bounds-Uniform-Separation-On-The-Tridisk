import Tridisk.Certificates.PinnedSlicePolygonData.Shard21Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard21Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard21Part02

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard21 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard21Part00 ++
  pinnedPolygonDataShard21Part01 ++
  pinnedPolygonDataShard21Part02

end Tridisk.Certificates
