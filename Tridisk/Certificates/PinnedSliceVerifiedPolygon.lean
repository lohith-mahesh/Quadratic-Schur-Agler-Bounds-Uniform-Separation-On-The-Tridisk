import Tridisk.Certificates.PinnedSlicePolygonReplay

/-! The interface between polygon replays and the pinned-slice domain cover.
All geometric and chord facts are attached to the same polygon and scale. -/

namespace Tridisk.Certificates

structure PinnedPolygonCertificate where
  polygon : PinnedPolygon
  cap : ℕ
  covers : ∀ z : ℂ, (|z.re|/(polygon.scaleX : ℝ) +
      2*(polygon.shiftLow : ℝ)/(polygon.scaleX : ℝ))^2 + (z.im/(polygon.scaleY : ℝ))^2 ≤ 1 →
    z ∈ convexHull ℝ (Set.range (chordRationalPoint ∘ polygon.vertex) ∪
      Set.range (fun i => -chordRationalPoint (polygon.vertex i)))
  chords : ∀ i j k : Fin ((polygon.count+1)+(polygon.count+1)), i ≤ j → j ≤ k →
    ‖chordRationalPoint (polygon.vertex i) - chordRationalPoint (polygon.vertex j)‖ +
    ‖chordRationalPoint (polygon.vertex j) - chordRationalPoint (polygon.vertex k)‖ +
    ‖chordRationalPoint (polygon.vertex k) + chordRationalPoint (polygon.vertex i)‖ ≤
      (cap : ℝ)/100000000

/-- Verify the dimension, positive scales and shift associated with a polygon. -/
def PinnedPolygon.shapeCheck (P : PinnedPolygon) : Bool :=
  decide (0 < P.subdivisions ∧ 0 < P.count ∧ 0 < P.scaleX ∧ 0 < P.scaleY ∧
    0 ≤ P.shift ∧ P.shift ≤ 1)

/-- Turn the closed numerical checks into an exact polygon certificate. -/
def PinnedPolygonReplay.certify (P : PinnedPolygon) (R : PinnedPolygonReplay)
    (hs : P.shapeCheck = true) (hc : R.coordinatesCheck P 100000000 = true)
    (hd : R.distancesCheck P = true) (ht : R.triplesCheck P = true) :
    PinnedPolygonCertificate := by
  have h : 0 < P.subdivisions ∧ 0 < P.count ∧ 0 < P.scaleX ∧ 0 < P.scaleY ∧
      0 ≤ P.shift ∧ P.shift ≤ 1 := of_decide_eq_true hs
  exact ⟨P,R.cap,P.covers h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
    fun i j k hij hjk => R.chord_sum_le P 100000000 (by decide) hc hd ht hij hjk⟩

end Tridisk.Certificates
