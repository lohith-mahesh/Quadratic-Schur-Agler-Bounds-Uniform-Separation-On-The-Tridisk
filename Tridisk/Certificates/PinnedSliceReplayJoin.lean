import Tridisk.Certificates.PinnedSliceVerifiedPolygon
import Tridisk.Certificates.PinnedSliceRadialRawCover
import Tridisk.MixedDegree.PinnedSliceCertifiedBound

/-! Exact joins between the structural forest, radial rows and polygon
records. The arithmetic of each join is checked, not inferred from its index. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- The rational counterpart of the interpreted raw radial fraction. -/
def RadialRawRat.asRat (x : RadialRawRat) : ℚ := (x.num : ℚ)/(x.den : ℚ)

theorem RadialRawRat.cast_asRat (x : RadialRawRat) : (x.asRat : ℝ) = x.val := by
  simp [RadialRawRat.asRat,RadialRawRat.val]

private def pinnedSliceDeficitQ (a β : ℚ) : ℚ :=
  β*(1+(2*a+β)/((11899/50000)+a*(2*a+11899/50000+β)/(1-a)))

private theorem cast_pinnedSliceDeficitQ (a β : ℚ) :
    (pinnedSliceDeficitQ a β : ℝ) = pinnedSliceDeficit (11899/50000) (a : ℝ) (β : ℝ) := by
  simp only [pinnedSliceDeficitQ,pinnedSliceDeficit,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]

/-- The exact rational checks needed to use a verified polygon at a given
rectangle. A polygon can be reused when it is outward for multiple boxes. -/
def pinnedSlicePolygonHeaderCheck (R : PinnedSliceRectangle) (β : ℚ) (P : PinnedPolygon) (cap : ℕ) : Bool :=
  let e := pinnedSliceDeficitQ R.aHi β
  let Uhi := 2*R.aHi+e
  decide (R.aHi ≤ 19/100 ∧ 0 ≤ β ∧ β ≤ 3/125 ∧ Uhi < 11/25 ∧
    0 ≤ P.shiftLow ∧ P.shiftLow ≤ 2*R.aLo+e ∧
    8*Uhi ≤ P.scaleX^2 ∧ 8*e ≤ P.scaleY^2 ∧
    (cap : ℚ)/200000000 < 4*R.mLo)

/-- Interpret a verified polygon using the exact rectangle header. -/
noncomputable def pinnedSlicePolygonCell_of_header (R : PinnedSliceRectangle) (β : ℚ)
    (P : PinnedPolygonCertificate)
    (h : pinnedSlicePolygonHeaderCheck R β P.polygon P.cap = true) :
    PinnedSlicePolygonCell R β := by
  have hraw := of_decide_eq_true h
  obtain ⟨ha,hβ,hβ',hU,hL,hL',hX,hY,hcap⟩ := hraw
  have re := cast_pinnedSliceDeficitQ R.aHi β
  have hUr : ((2*R.aHi+pinnedSliceDeficitQ R.aHi β : ℚ) : ℝ) =
      2*(R.aHi : ℝ)+pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ) := by
    simp [re]
  have hLr : ((2*R.aLo+pinnedSliceDeficitQ R.aHi β : ℚ) : ℝ) =
      2*(R.aLo : ℝ)+pinnedSliceDeficit (11899/50000) (R.aHi : ℝ) (β : ℝ) := by
    simp [re]
  refine ⟨_,chordRationalPoint ∘ P.polygon.vertex,
    P.polygon.shiftLow,P.polygon.scaleX,P.polygon.scaleY,(P.cap : ℝ)/100000000,
    ?_,?_,?_,?_,?_,?_,?_,?_,P.covers,P.chords,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 ha
  · exact_mod_cast hβ
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hβ'
  · rw [← hUr]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 hU
  · exact_mod_cast hL
  · rw [← hLr]; exact_mod_cast hL'
  · rw [← hUr]; exact_mod_cast hX
  · rw [← re]; exact_mod_cast hY
  · have h' : (P.cap : ℝ)/200000000 < 4*(R.mLo : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_mul] using
        (Rat.cast_lt (K := ℝ)).2 hcap
    convert h' using 1
    ring

/-- Assemble indexed checked data. All equalities used to identify one
certificate row with a forest node remain explicit obligations. -/
def pinnedSliceCompleteCertificate_of_indexed
    (C : ℚ → ℚ → Bool) (L : PinnedSliceRectangle → ℕ → Bool)
    (F : Fin 190 → Fin 25 → PinnedSliceRectangleTree)
    (Mrow : Fin 250 → RadialRawM) (Brow : Fin 2719 → RadialRawB)
    (Rrow : Fin 2719 → PinnedSliceRectangle)
    (Prow : Fin 2719 → PinnedPolygonCertificate)
    (checkedM : ∀ i, (Mrow i).cell.check = true)
    (checkedB : ∀ i, (Brow i).cell.check = true)
    (capMatch : ∀ a m, C a m = true →
      ∃ i, a=(Mrow i).a.asRat ∧ m=(Mrow i).cap.asRat)
    (leafMatch : ∀ R j, L R j = true → ∃ i : Fin 2719, i.val=j ∧ R=Rrow i)
    (radialMatch : ∀ i, (Rrow i).aLo=(Brow i).a.asRat ∧ (Rrow i).mHi=(Brow i).m.asRat)
    (checkedHeader : ∀ i, pinnedSlicePolygonHeaderCheck (Rrow i) (Brow i).beta.asRat
      (Prow i).polygon (Prow i).cap = true)
    (verified : ∀ i j, (F i j).check (11899/50000) C L (pinnedSliceRootRectangle i j) = true) :
    PinnedSliceCompleteCertificate := by
  refine ⟨C,L,F,?_,?_,verified⟩
  · intro a₀ cap h
    obtain ⟨i,rfl,rfl⟩ := capMatch a₀ cap h
    intro a b d _ ha htor r hr hr'
    have ha' : (Mrow i).a.val ≤ a :=
      (RadialRawRat.cast_asRat _).symm.le.trans ha
    have hrad := RadialRawM.sound (Mrow i) (checkedM i) a b d ha' htor r hr hr'
    rwa [RadialRawRat.cast_asRat]
  · intro R j h
    obtain ⟨i,_,rfl⟩ := leafMatch R j h
    refine ⟨(Brow i).beta.asRat,?_,⟨pinnedSlicePolygonCell_of_header (Rrow i)
      (Brow i).beta.asRat (Prow i) (checkedHeader i)⟩⟩
    intro a b d _ ha htor hm r hr hr'
    rw [(radialMatch i).1,RadialRawRat.cast_asRat] at ha
    have hm' : ∀ x : ℝ, 0≤x → x≤1 → pinnedSliceRadialGain a b d x ≤ (Brow i).m.val := by
      simpa only [(radialMatch i).2,RadialRawRat.cast_asRat] using hm
    rw [RadialRawRat.cast_asRat]
    exact RadialRawB.sound (Brow i) (checkedB i) a (Brow i).m.val b d ha le_rfl htor hm' r hr hr'

end Tridisk.Certificates
