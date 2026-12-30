import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Replay1
import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients2

/-! A batch of exact local Bernstein subdivisions. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region60 : OutsideWitness retained box60 coeff60 :=
  outsideWitness_of_split (a := coeff60) (axis := .third) (by decide +kernel)
    (by decide +kernel) region61 region62

theorem region56 : OutsideWitness retained box56 coeff56 :=
  outsideWitness_of_split (a := coeff56) (axis := .second) (by decide +kernel)
    (by decide +kernel) region57 region60

theorem region48 : OutsideWitness retained box48 coeff48 :=
  outsideWitness_of_split (a := coeff48) (axis := .first) (by decide +kernel)
    (by decide +kernel) region49 region56

theorem region46 : OutsideWitness retained box46 coeff46 :=
  outsideWitness_of_split (a := coeff46) (axis := .third) (by decide +kernel)
    (by decide +kernel) region47 region48

theorem region44 : OutsideWitness retained box44 coeff44 :=
  outsideWitness_of_split (a := coeff44) (axis := .second) (by decide +kernel)
    (by decide +kernel) region45 region46

theorem region69 : OutsideWitness retained box69 coeff69 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region43 : OutsideWitness retained box43 coeff43 :=
  outsideWitness_of_split (a := coeff43) (axis := .first) (by decide +kernel)
    (by decide +kernel) region44 region69

theorem region41 : OutsideWitness retained box41 coeff41 :=
  outsideWitness_of_split (a := coeff41) (axis := .third) (by decide +kernel)
    (by decide +kernel) region42 region43

theorem region70 : OutsideWitness retained box70 coeff70 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region40 : OutsideWitness retained box40 coeff40 :=
  outsideWitness_of_split (a := coeff40) (axis := .second) (by decide +kernel)
    (by decide +kernel) region41 region70

theorem region71 : OutsideWitness retained box71 coeff71 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region39 : OutsideWitness retained box39 coeff39 :=
  outsideWitness_of_split (a := coeff39) (axis := .first) (by decide +kernel)
    (by decide +kernel) region40 region71

theorem region37 : OutsideWitness retained box37 coeff37 :=
  outsideWitness_of_split (a := coeff37) (axis := .third) (by decide +kernel)
    (by decide +kernel) region38 region39

theorem region72 : OutsideWitness retained box72 coeff72 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region36 : OutsideWitness retained box36 coeff36 :=
  outsideWitness_of_split (a := coeff36) (axis := .second) (by decide +kernel)
    (by decide +kernel) region37 region72

theorem region73 : OutsideWitness retained box73 coeff73 :=
  outsideWitness_of_check (n := 1) (axis := .second) (by decide +kernel)

theorem region35 : OutsideWitness retained box35 coeff35 :=
  outsideWitness_of_split (a := coeff35) (axis := .first) (by decide +kernel)
    (by decide +kernel) region36 region73

theorem region33 : OutsideWitness retained box33 coeff33 :=
  outsideWitness_of_split (a := coeff33) (axis := .third) (by decide +kernel)
    (by decide +kernel) region34 region35

theorem region74 : OutsideWitness retained box74 coeff74 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region32 : OutsideWitness retained box32 coeff32 :=
  outsideWitness_of_split (a := coeff32) (axis := .second) (by decide +kernel)
    (by decide +kernel) region33 region74

theorem region6 : OutsideWitness retained box6 coeff6 :=
  outsideWitness_of_split (a := coeff6) (axis := .first) (by decide +kernel)
    (by decide +kernel) region7 region32

end Tridisk.FreeCoordinate.PeakCertificate22
