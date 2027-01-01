import Tridisk.Certificates.PinnedSliceRadialRaw
import Tridisk.MixedDegree.PinnedSliceRadialEnclosure

/-! Integer-only no-gap covers and their exact radial interpretation. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

abbrev RadialRawPiece := RadialRawRat × RadialRawRat

def rawZero : RadialRawRat := ⟨0,1⟩
def rawOne : RadialRawRat := ⟨1,1⟩
def rawLeft : RadialRawRat := ⟨7,20⟩
def rawRight : RadialRawRat := ⟨13,20⟩
def rawGain : RadialRawRat := ⟨11899,50000⟩
def rawOffBand : RadialRawRat := ⟨91,400⟩

@[simp] theorem radialRawRat_val_zero : rawZero.val = 0 := by norm_num [rawZero,RadialRawRat.val]
@[simp] theorem radialRawRat_val_one : rawOne.val = 1 := by norm_num [rawOne,RadialRawRat.val]
@[simp] theorem radialRawRat_val_left : rawLeft.val = 7/20 := by norm_num [rawLeft,RadialRawRat.val]
@[simp] theorem radialRawRat_val_right : rawRight.val = 13/20 := by norm_num [rawRight,RadialRawRat.val]
@[simp] theorem radialRawRat_val_gain : rawGain.val = 11899/50000 := by norm_num [rawGain,RadialRawRat.val]
@[simp] theorem radialRawRat_val_offBand : rawOffBand.val = 91/400 := by norm_num [rawOffBand,RadialRawRat.val]

/-- The next piece begins at the previous end; the final end reaches 13/20. -/
def pinnedSliceRadialRawCover (a g β : RadialRawRat) (lo : RadialRawRat) :
    List RadialRawPiece → Bool
  | [] => rawRight.le lo
  | (hi,h) :: rest =>
      (hi.good && h.good && lo.lt hi && rawZero.le h && h.lt rawOne &&
        pinnedSliceRadialRawPiece a g β h lo hi) &&
      pinnedSliceRadialRawCover a g β hi rest

theorem pinnedSliceRadialRawCover_sound (a g β lo : RadialRawRat) (pieces : List RadialRawPiece)
    (ha : a.good = true) (hg : g.good = true) (hβ : β.good = true) (hlo : lo.good = true)
    (hc : pinnedSliceRadialRawCover a g β lo pieces = true) (x : ℝ)
    (hl : lo.val < x) (hu : x ≤ 13/20) :
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ 0 ≤ pinnedSliceRadialCapPolynomial a.val g.val β.val h x := by
  induction pieces generalizing lo with
  | nil =>
    have hh := RadialRawRat.le_sound (x := rawRight) (y := lo) (by decide) hlo hc
    simp only [radialRawRat_val_right] at hh
    exact (not_lt_of_ge (hu.trans hh) hl).elim
  | cons row rest ih =>
    obtain ⟨hi,h⟩ := row
    simp only [pinnedSliceRadialRawCover,Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨hhi,hh⟩,hlu⟩,hh0⟩,hh1⟩,hp⟩,hr⟩
    have hL := RadialRawRat.lt_sound hlo hhi hlu
    have h0 : 0 ≤ h.val := by
      simpa only [radialRawRat_val_zero] using RadialRawRat.le_sound (x := rawZero) (by decide) hh hh0
    have h1 : h.val < 1 := by
      simpa only [radialRawRat_val_one] using RadialRawRat.lt_sound (y := rawOne) hh (by decide) hh1
    by_cases hxu : x ≤ hi.val
    · exact ⟨h.val,h0,h1,pinnedSliceRadialRawPiece_sound a g β h lo hi x ha hg hβ hh hlo hhi
        h0 h1 hL hl.le hxu hp⟩
    · exact ih hi hhi hr (lt_of_not_ge hxu)

/-- Integer cross-product for joining a low-radius gain ceiling to a cover. -/
def pinnedSliceRadialRawLow (m g β lo : RadialRawRat) : Bool :=
  let lD := (lo.den : ℤ)^2
  let lN := lo.num^2
  decide (m.num*(g.den : ℤ)*β.den*lD ≤
    g.num*(m.den : ℤ)*β.den*lD + β.num*(m.den : ℤ)*g.den*(lD-lN))

theorem pinnedSliceRadialRawLow_sound (m g β lo : RadialRawRat)
    (hm : m.good = true) (hg : g.good = true) (hβ : β.good = true) (hlo : lo.good = true)
    (hc : pinnedSliceRadialRawLow m g β lo = true) :
    m.val ≤ g.val+β.val*(1-lo.val^2) := by
  have hmD := RadialRawRat.den_pos hm
  have hgD := RadialRawRat.den_pos hg
  have hβD := RadialRawRat.den_pos hβ
  have hloD := RadialRawRat.den_pos hlo
  let D := (m.den : ℝ)*g.den*β.den*(lo.den : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  apply le_of_mul_le_mul_left _ hD
  have he : D*(g.val+β.val*(1-lo.val^2))-D*m.val =
      (g.num : ℝ)*(m.den : ℝ)*β.den*(lo.den : ℝ)^2+
      (β.num : ℝ)*(m.den : ℝ)*g.den*((lo.den : ℝ)^2-(lo.num : ℝ)^2)-
      (m.num : ℝ)*(g.den : ℝ)*β.den*(lo.den : ℝ)^2 := by
    dsimp [D,RadialRawRat.val]
    field_simp [hmD.ne',hgD.ne',hβD.ne',hloD.ne']
    <;> ring
  have hc' : m.num*(g.den : ℤ)*β.den*(lo.den : ℤ)^2 ≤
      g.num*(m.den : ℤ)*β.den*(lo.den : ℤ)^2+
      β.num*(m.den : ℤ)*g.den*((lo.den : ℤ)^2-lo.num^2) := of_decide_eq_true hc
  have hc'' : (m.num : ℝ)*(g.den : ℝ)*β.den*(lo.den : ℝ)^2 ≤
      (g.num : ℝ)*(m.den : ℝ)*β.den*(lo.den : ℝ)^2+
      (β.num : ℝ)*(m.den : ℝ)*g.den*((lo.den : ℝ)^2-(lo.num : ℝ)^2) := by exact_mod_cast hc'
  linarith only [he,hc'']

/-- Common fields of a maximum-gain or beta row. -/
structure RadialRawCell where
  a : RadialRawRat
  g : RadialRawRat
  beta : RadialRawRat
  m : RadialRawRat
  lo : RadialRawRat
  pieces : List RadialRawPiece

def RadialRawCell.check (C : RadialRawCell) : Bool :=
  (C.a.good && C.g.good && C.beta.good && C.m.good && C.lo.good &&
    rawZero.le C.a && rawOffBand.le C.g && rawZero.le C.beta &&
    rawLeft.le C.lo && C.lo.le rawRight && pinnedSliceRadialRawLow C.m C.g C.beta C.lo) &&
    pinnedSliceRadialRawCover C.a C.g C.beta C.lo C.pieces

theorem RadialRawCell.sound (C : RadialRawCell) (hc : C.check = true)
    (a : ℝ) (b d : ℂ) (ha : C.a.val ≤ a)
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hm : ∀ x : ℝ, 0 ≤ x → x ≤ C.lo.val → pinnedSliceRadialGain a b d x ≤ C.m.val)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    pinnedSliceRadialGain a b d x ≤ C.g.val+C.beta.val*(1-x^2) := by
  simp only [RadialRawCell.check,Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haD,hgD⟩,hβD⟩,hmD⟩,hlD⟩,ha0⟩,hg0⟩,hβ0⟩,hl0⟩,_⟩,hlow⟩,hcover⟩
  have ha₀ : 0 ≤ C.a.val := by
    simpa only [radialRawRat_val_zero] using RadialRawRat.le_sound (x := rawZero) (by decide) haD ha0
  have hg : 91/400 ≤ C.g.val := by
    simpa only [radialRawRat_val_offBand] using RadialRawRat.le_sound (x := rawOffBand) (by decide) hgD hg0
  have hβ : 0 ≤ C.beta.val := by
    simpa only [radialRawRat_val_zero] using RadialRawRat.le_sound (x := rawZero) (by decide) hβD hβ0
  have hl : 0 ≤ C.lo.val := (by norm_num : (0:ℝ) ≤ 7/20).trans (by
    simpa only [radialRawRat_val_left] using RadialRawRat.le_sound (x := rawLeft) (by decide) hlD hl0)
  have hlow' := pinnedSliceRadialRawLow_sound C.m C.g C.beta C.lo hmD hgD hβD hlD hlow
  by_cases hlarge : (13/20 : ℝ) < x
  · have h1 := pinnedSliceRadialGain_le_of_off_band a x b d (ha₀.trans ha) hx hx'
      (Or.inr hlarge.le) htor
    have h2 : 0 ≤ C.beta.val*(1-x^2) := by
      apply mul_nonneg hβ
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by positivity)]
    linarith only [h1,hg,h2]
  by_cases hsmall : x ≤ C.lo.val
  · have hsq := (sq_le_sq₀ hx hl).2 hsmall
    exact (hm x hx hsmall).trans (hlow'.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hβ) _))
  · obtain ⟨h,hh,hh',hP⟩ := pinnedSliceRadialRawCover_sound C.a C.g C.beta C.lo C.pieces
      haD hgD hβD hlD hcover x (lt_of_not_ge hsmall) (le_of_not_gt hlarge)
    exact pinnedSliceRadialGain_le_of_squared_cap C.a.val a C.g.val C.beta.val h x b d
      ha₀ ha (by linarith only [hg]) hβ hh hh' hx hx' htor hP

/-- Public maximum-gain row. Its gain cap is constant at all radii. -/
structure RadialRawM where
  a : RadialRawRat
  cap : RadialRawRat
  pieces : List RadialRawPiece

def RadialRawM.cell (R : RadialRawM) : RadialRawCell :=
  ⟨R.a,R.cap,rawZero,R.cap,rawLeft,R.pieces⟩

theorem RadialRawM.sound (R : RadialRawM) (hc : R.cell.check = true)
    (a : ℝ) (b d : ℂ) (ha : R.a.val ≤ a)
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    pinnedSliceRadialGain a b d x ≤ R.cap.val := by
  have hc' := hc
  simp only [RadialRawM.cell,RadialRawCell.check,Bool.and_eq_true] at hc'
  rcases hc' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haD,hgD⟩,_⟩,_⟩,_⟩,ha0⟩,hg0⟩,_⟩,_⟩,_⟩,_⟩,_⟩
  have ha₀ : 0 ≤ R.a.val := by
    simpa only [radialRawRat_val_zero] using RadialRawRat.le_sound (x := rawZero) (by decide) haD ha0
  have hg : 91/400 ≤ R.cap.val := by
    simpa only [radialRawRat_val_offBand] using RadialRawRat.le_sound (x := rawOffBand) (by decide) hgD hg0
  have hmain := RadialRawCell.sound R.cell hc a b d ha htor (by
    intro s hs hs'
    have hs'' : s ≤ 7/20 := by simpa only [RadialRawM.cell,radialRawRat_val_left] using hs'
    exact (pinnedSliceRadialGain_le_of_off_band a s b d (ha₀.trans ha) hs
      (hs''.trans (by norm_num)) (Or.inl hs'') htor).trans hg) x hx hx'
  simpa only [RadialRawM.cell,radialRawRat_val_zero,zero_mul,add_zero] using hmain

/-- Public beta row in the certificate's exact B-leaf order. -/
structure RadialRawB where
  a : RadialRawRat
  m : RadialRawRat
  beta : RadialRawRat
  lo : RadialRawRat
  pieces : List RadialRawPiece

def RadialRawB.cell (R : RadialRawB) : RadialRawCell :=
  ⟨R.a,rawGain,R.beta,R.m,R.lo,R.pieces⟩

theorem RadialRawB.sound (R : RadialRawB) (hc : R.cell.check = true)
    (a m : ℝ) (b d : ℂ) (ha : R.a.val ≤ a) (hm : m ≤ R.m.val)
    (htor : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1)
    (hmax : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pinnedSliceRadialGain a b d x ≤ m)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    pinnedSliceRadialGain a b d x ≤ 11899/50000+R.beta.val*(1-x^2) := by
  have hc' := hc
  simp only [RadialRawB.cell,RadialRawCell.check,Bool.and_eq_true] at hc'
  rcases hc' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,hlD⟩,_⟩,_⟩,_⟩,_⟩,hlo⟩,_⟩,_⟩
  have hlo' : R.lo.val ≤ (13:ℝ)/20 := by
    simpa only [radialRawRat_val_right] using RadialRawRat.le_sound (y := rawRight) hlD (by decide) hlo
  have hmain := RadialRawCell.sound R.cell hc a b d ha htor
    (fun s hs hs' => (hmax s hs (hs'.trans (hlo'.trans (by norm_num)))).trans hm) x hx hx'
  simpa only [RadialRawB.cell,radialRawRat_val_gain] using hmain

end Tridisk.Certificates
