import Tridisk.FreeCoordinate.PeakCertificates.Canonical.Coefficients5

/-! A disjoint exact subdivision subtree of the canonical contact chart. -/
namespace Tridisk.FreeCoordinate.PeakCertificate22
open Certificates.BernsteinCube
set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem region162 : OutsideWitness retained box162 coeff162 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region166 : OutsideWitness retained box166 coeff166 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region167 : OutsideWitness retained box167 coeff167 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region165 : OutsideWitness retained box165 coeff165 :=
  outsideWitness_of_split (a := coeff165) (axis := .first) (by decide +kernel)
    (by decide +kernel) region166 region167

theorem region169 : OutsideWitness retained box169 coeff169 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region170 : OutsideWitness retained box170 coeff170 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region168 : OutsideWitness retained box168 coeff168 :=
  outsideWitness_of_split (a := coeff168) (axis := .first) (by decide +kernel)
    (by decide +kernel) region169 region170

theorem region164 : OutsideWitness retained box164 coeff164 :=
  outsideWitness_of_split (a := coeff164) (axis := .third) (by decide +kernel)
    (by decide +kernel) region165 region168

theorem region175 : OutsideWitness retained box175 coeff175 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region176 : OutsideWitness retained box176 coeff176 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region174 : OutsideWitness retained box174 coeff174 :=
  outsideWitness_of_split (a := coeff174) (axis := .third) (by decide +kernel)
    (by decide +kernel) region175 region176

theorem region177 : OutsideWitness retained box177 coeff177 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region173 : OutsideWitness retained box173 coeff173 :=
  outsideWitness_of_split (a := coeff173) (axis := .second) (by decide +kernel)
    (by decide +kernel) region174 region177

theorem region180 : OutsideWitness retained box180 coeff180 :=
  outsideWitness_of_check (n := 2) (axis := .first) (by decide +kernel)

theorem region181 : OutsideWitness retained box181 coeff181 :=
  outsideWitness_of_check (n := 3) (axis := .first) (by decide +kernel)

theorem region179 : OutsideWitness retained box179 coeff179 :=
  outsideWitness_of_split (a := coeff179) (axis := .third) (by decide +kernel)
    (by decide +kernel) region180 region181

theorem region182 : OutsideWitness retained box182 coeff182 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region178 : OutsideWitness retained box178 coeff178 :=
  outsideWitness_of_split (a := coeff178) (axis := .second) (by decide +kernel)
    (by decide +kernel) region179 region182

theorem region172 : OutsideWitness retained box172 coeff172 :=
  outsideWitness_of_split (a := coeff172) (axis := .first) (by decide +kernel)
    (by decide +kernel) region173 region178

theorem region183 : OutsideWitness retained box183 coeff183 :=
  outsideWitness_of_check (n := 4) (axis := .first) (by decide +kernel)

theorem region171 : OutsideWitness retained box171 coeff171 :=
  outsideWitness_of_split (a := coeff171) (axis := .third) (by decide +kernel)
    (by decide +kernel) region172 region183

theorem region163 : OutsideWitness retained box163 coeff163 :=
  outsideWitness_of_split (a := coeff163) (axis := .second) (by decide +kernel)
    (by decide +kernel) region164 region171

theorem region161 : OutsideWitness retained box161 coeff161 :=
  outsideWitness_of_split (a := coeff161) (axis := .first) (by decide +kernel)
    (by decide +kernel) region162 region163

theorem region185 : OutsideWitness retained box185 coeff185 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region187 : OutsideWitness retained box187 coeff187 :=
  outsideWitness_of_check (n := 3) (axis := .third) (by decide +kernel)

theorem region190 : OutsideWitness retained box190 coeff190 :=
  outsideWitness_of_check (n := 0) (axis := .second) (by decide +kernel)

theorem region191 : OutsideWitness retained box191 coeff191 :=
  outsideWitness_of_check (n := 4) (axis := .second) (by decide +kernel)

theorem region189 : OutsideWitness retained box189 coeff189 :=
  outsideWitness_of_split (a := coeff189) (axis := .first) (by decide +kernel)
    (by decide +kernel) region190 region191

theorem region192 : OutsideWitness retained box192 coeff192 :=
  outsideWitness_of_check (n := 0) (axis := .first) (by decide +kernel)

theorem region188 : OutsideWitness retained box188 coeff188 :=
  outsideWitness_of_split (a := coeff188) (axis := .third) (by decide +kernel)
    (by decide +kernel) region189 region192

theorem region186 : OutsideWitness retained box186 coeff186 :=
  outsideWitness_of_split (a := coeff186) (axis := .second) (by decide +kernel)
    (by decide +kernel) region187 region188

theorem region184 : OutsideWitness retained box184 coeff184 :=
  outsideWitness_of_split (a := coeff184) (axis := .first) (by decide +kernel)
    (by decide +kernel) region185 region186

theorem region160 : OutsideWitness retained box160 coeff160 :=
  outsideWitness_of_split (a := coeff160) (axis := .third) (by decide +kernel)
    (by decide +kernel) region161 region184

theorem region193 : OutsideWitness retained box193 coeff193 :=
  outsideWitness_of_check (n := 0) (axis := .third) (by decide +kernel)

theorem region159 : OutsideWitness retained box159 coeff159 :=
  outsideWitness_of_split (a := coeff159) (axis := .second) (by decide +kernel)
    (by decide +kernel) region160 region193

end Tridisk.FreeCoordinate.PeakCertificate22
