import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients7

/-! Exact coefficient equalities at child edges of the canonical branch. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem edge243Left :
    (splitTable .second .left coeff243).table = coeff244.table := by decide +kernel

theorem edge243Right :
    (splitTable .second .right coeff243).table = coeff245.table := by decide +kernel

theorem edge97Left :
    (splitTable .first .left coeff97).table = coeff98.table := by decide +kernel

theorem edge97Right :
    (splitTable .first .right coeff97).table = coeff243.table := by decide +kernel

theorem edge254Left :
    (splitTable .first .left coeff254).table = coeff255.table := by decide +kernel

theorem edge254Right :
    (splitTable .first .right coeff254).table = coeff256.table := by decide +kernel

theorem edge96Left :
    (splitTable .third .left coeff96).table = coeff97.table := by decide +kernel

theorem edge96Right :
    (splitTable .third .right coeff96).table = coeff254.table := by decide +kernel

theorem edge257Left :
    (splitTable .third .left coeff257).table = coeff258.table := by decide +kernel

theorem edge257Right :
    (splitTable .third .right coeff257).table = coeff259.table := by decide +kernel

theorem edge95Left :
    (splitTable .second .left coeff95).table = coeff96.table := by decide +kernel

theorem edge95Right :
    (splitTable .second .right coeff95).table = coeff257.table := by decide +kernel

theorem edge260Left :
    (splitTable .second .left coeff260).table = coeff261.table := by decide +kernel

theorem edge260Right :
    (splitTable .second .right coeff260).table = coeff262.table := by decide +kernel

theorem edge94Left :
    (splitTable .first .left coeff94).table = coeff95.table := by decide +kernel

theorem edge94Right :
    (splitTable .first .right coeff94).table = coeff260.table := by decide +kernel

theorem edge93Left :
    (splitTable .third .left coeff93).table = coeff94.table := by decide +kernel

theorem edge93Right :
    (splitTable .third .right coeff93).table = coeff263.table := by decide +kernel

theorem edge92Left :
    (splitTable .second .left coeff92).table = coeff93.table := by decide +kernel

theorem edge92Right :
    (splitTable .second .right coeff92).table = coeff264.table := by decide +kernel

theorem edge91Left :
    (splitTable .first .left coeff91).table = coeff92.table := by decide +kernel

theorem edge91Right :
    (splitTable .first .right coeff91).table = coeff265.table := by decide +kernel

theorem edge90Left :
    (splitTable .third .left coeff90).table = coeff91.table := by decide +kernel

theorem edge90Right :
    (splitTable .third .right coeff90).table = coeff266.table := by decide +kernel

theorem edge89Left :
    (splitTable .second .left coeff89).table = coeff90.table := by decide +kernel

theorem edge89Right :
    (splitTable .second .right coeff89).table = coeff267.table := by decide +kernel

end Tridisk.FreeCoordinate.PeakCertificate22
