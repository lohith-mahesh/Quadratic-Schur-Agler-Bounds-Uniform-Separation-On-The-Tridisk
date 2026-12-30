import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients6

/-! Exact coefficient equalities at child edges of the canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem edge104Left :
    (splitTable .first .left coeff104).table = coeff105.table := by decide +kernel

theorem edge104Right :
    (splitTable .first .right coeff104).table = coeff106.table := by decide +kernel

theorem edge103Left :
    (splitTable .third .left coeff103).table = coeff104.table := by decide +kernel

theorem edge103Right :
    (splitTable .third .right coeff103).table = coeff107.table := by decide +kernel

theorem edge102Left :
    (splitTable .second .left coeff102).table = coeff103.table := by decide +kernel

theorem edge102Right :
    (splitTable .second .right coeff102).table = coeff108.table := by decide +kernel

theorem edge158Left :
    (splitTable .first .left coeff158).table = coeff159.table := by decide +kernel

theorem edge158Right :
    (splitTable .first .right coeff158).table = coeff194.table := by decide +kernel

theorem edge215Left :
    (splitTable .first .left coeff215).table = coeff216.table := by decide +kernel

theorem edge215Right :
    (splitTable .first .right coeff215).table = coeff217.table := by decide +kernel

theorem edge157Left :
    (splitTable .third .left coeff157).table = coeff158.table := by decide +kernel

theorem edge157Right :
    (splitTable .third .right coeff157).table = coeff215.table := by decide +kernel

theorem edge156Left :
    (splitTable .second .left coeff156).table = coeff157.table := by decide +kernel

theorem edge156Right :
    (splitTable .second .right coeff156).table = coeff218.table := by decide +kernel

theorem edge154Left :
    (splitTable .first .left coeff154).table = coeff155.table := by decide +kernel

theorem edge154Right :
    (splitTable .first .right coeff154).table = coeff156.table := by decide +kernel

theorem edge130Left :
    (splitTable .third .left coeff130).table = coeff131.table := by decide +kernel

theorem edge130Right :
    (splitTable .third .right coeff130).table = coeff154.table := by decide +kernel

theorem edge129Left :
    (splitTable .second .left coeff129).table = coeff130.table := by decide +kernel

theorem edge129Right :
    (splitTable .second .right coeff129).table = coeff219.table := by decide +kernel

theorem edge224Left :
    (splitTable .second .left coeff224).table = coeff225.table := by decide +kernel

theorem edge224Right :
    (splitTable .second .right coeff224).table = coeff226.table := by decide +kernel

theorem edge223Left :
    (splitTable .first .left coeff223).table = coeff224.table := by decide +kernel

theorem edge223Right :
    (splitTable .first .right coeff223).table = coeff227.table := by decide +kernel

theorem edge221Left :
    (splitTable .third .left coeff221).table = coeff222.table := by decide +kernel

theorem edge221Right :
    (splitTable .third .right coeff221).table = coeff223.table := by decide +kernel

theorem edge220Left :
    (splitTable .second .left coeff220).table = coeff221.table := by decide +kernel

theorem edge220Right :
    (splitTable .second .right coeff220).table = coeff228.table := by decide +kernel

theorem edge128Left :
    (splitTable .first .left coeff128).table = coeff129.table := by decide +kernel

theorem edge128Right :
    (splitTable .first .right coeff128).table = coeff220.table := by decide +kernel

end Tridisk.FreeCoordinate.PeakCertificate22
