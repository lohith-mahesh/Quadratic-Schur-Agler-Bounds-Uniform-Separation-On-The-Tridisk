import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part00
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part01
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part02
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part03
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part04
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part05
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part06
import Tridisk.Certificates.PinnedSlicePolygonData.Shard17Part07

/-! Combine independently kernel-checked parts of this polygon certificate shard. -/

namespace Tridisk.Certificates

def pinnedPolygonDataShard17 : Array PinnedPolygonCertificate :=
  pinnedPolygonDataShard17Part00 ++
  pinnedPolygonDataShard17Part01 ++
  pinnedPolygonDataShard17Part02 ++
  pinnedPolygonDataShard17Part03 ++
  pinnedPolygonDataShard17Part04 ++
  pinnedPolygonDataShard17Part05 ++
  pinnedPolygonDataShard17Part06 ++
  pinnedPolygonDataShard17Part07

end Tridisk.Certificates
