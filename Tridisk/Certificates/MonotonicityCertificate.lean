import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion2
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion127
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion201
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion292
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion351
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion478
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion587
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion650
import Tridisk.Certificates.DerivativeCovers.Monotonicity.MonotonicityRegion731

namespace Tridisk.Certificates.TriangleDerivativeChecks

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem monoPiece200 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨13207333672845, 14293651161088⟩) :=
  splitAxis0 .monotonicity (11294183440515) (11945094324158) (12596005207802) ⟨11294183440515, 11962686510203⟩ ⟨13207333672845, 14293651161088⟩ monoPiece201 monoPiece292
private theorem monoPiece126 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨12121016184602, 14293651161088⟩) :=
  splitAxis2 .monotonicity (12121016184602) (13207333672845) (14293651161088) ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ monoPiece127 monoPiece200
private theorem monoPiece350 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨14293651161088, 15379968649331⟩) :=
  splitAxis0 .monotonicity (11294183440515) (11945094324158) (12596005207802) ⟨11294183440515, 11962686510203⟩ ⟨14293651161088, 15379968649331⟩ monoPiece351 monoPiece478
private theorem monoPiece586 : HasBounds .monotonicity (RectB ⟨11294183440515, 11945094324158⟩ ⟨11294183440515, 11962686510203⟩ ⟨15379968649331, 16466286137574⟩) :=
  splitAxis2 .monotonicity (15379968649331) (15923127393452) (16466286137574) ⟨11294183440515, 11945094324158⟩ ⟨11294183440515, 11962686510203⟩ monoPiece587 monoPiece650
private theorem monoPiece585 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨15379968649331, 16466286137574⟩) :=
  splitAxis0 .monotonicity (11294183440515) (11945094324158) (12596005207802) ⟨11294183440515, 11962686510203⟩ ⟨15379968649331, 16466286137574⟩ monoPiece586 monoPiece731
private theorem monoPiece349 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨14293651161088, 16466286137574⟩) :=
  splitAxis2 .monotonicity (14293651161088) (15379968649331) (16466286137574) ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ monoPiece350 monoPiece585
private theorem monoPiece125 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨12121016184602, 16466286137574⟩) :=
  splitAxis2 .monotonicity (12121016184602) (14293651161088) (16466286137574) ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ monoPiece126 monoPiece349
private theorem monoPiece1 : HasBounds .monotonicity (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨7775746231631, 16466286137574⟩) :=
  splitAxis2 .monotonicity (7775746231631) (12121016184602) (16466286137574) ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ monoPiece2 monoPiece125

theorem monoKernelBound : HasBounds .monotonicity (initialBox .monotonicity) := by
  have h : initialBox .monotonicity = (RectB ⟨11294183440515, 12596005207802⟩ ⟨11294183440515, 11962686510203⟩ ⟨7775746231631, 16466286137574⟩) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact monoPiece1

end Tridisk.Certificates.TriangleDerivativeChecks
