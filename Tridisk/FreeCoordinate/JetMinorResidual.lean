import Tridisk.FreeCoordinate.JetMinorData
import Tridisk.FreeCoordinate.CheckedApproximateInverse

/-! Sound interpretation of the exact residual checks for the
eighteen-column contact minor. -/

namespace Tridisk.FreeCoordinate

open Certificates Finset
open scoped Matrix

set_option maxRecDepth 4096

private theorem jetMinorScale_pos : 0 < jetMinorScale := by norm_num [jetMinorScale]

private theorem jetMinorEntry_sound {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses jetMinorScale t)
    (i j : Fin 18) (h : jetMinorEntryCheck i j = true) :
    (jetMinorEntryBox i j).Encloses jetMinorScale (selectedJetMinor t i j) := by
  unfold jetMinorEntryCheck at h
  cases hb : (jetMinorEntryExpr i j).enclosure jetMinorScale jetMinorParameterBox with
  | none => simp [hb] at h
  | some b =>
    rw [hb] at h
    have hc := of_decide_eq_true h
    have hB := IntervalExpr.enclosure_sound (jetMinorEntryExpr i j) jetMinorScale_pos ht hb
    exact ⟨(show ((jetMinorEntryBox i j).lower : ℝ) ≤ b.lower by exact_mod_cast hc.1).trans hB.1,
      hB.2.trans (show (b.upper : ℝ) ≤ (jetMinorEntryBox i j).upper by exact_mod_cast hc.2)⟩

theorem selectedJetMinor_entry_of_check {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses jetMinorScale t)
    (i j : Fin 18) (h : jetMinorEntryCheck i j = true) :
    (jetMinorEntryBox i j).Encloses jetMinorScale (selectedJetMinor t i j) :=
  jetMinorEntry_sound ht i j h

private def sumJetIntervals : (n : ℕ) → (Fin n → Interval) → Interval
  | 0, _ => ⟨0,0⟩
  | n+1, a => (a 0).add (sumJetIntervals n fun i => a i.succ)

private theorem sumJetIntervals_sound {n : ℕ} {a : Fin n → Interval} {x : Fin n → ℝ}
    (h : ∀ i, (a i).Encloses jetMinorScale (x i)) :
    (sumJetIntervals n a).Encloses jetMinorScale (∑ i, x i) := by
  induction n with
  | zero => simp [sumJetIntervals,Interval.Encloses]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact Interval.encloses_add (h 0) (ih (fun i => h i.succ))

private def inverseEntryBox (i j : Fin 18) : Interval :=
  Interval.encloseRational jetMinorScale (jetMinorInverseInt i j) (10^35)

private def jetResidualBox (i j : Fin 18) : Interval :=
  (Interval.encloseRational jetMinorScale (if i=j then 1 else 0) 1).sub
    (sumJetIntervals 18 fun k =>
      Interval.mul jetMinorScale (inverseEntryBox i k) (jetMinorEntryBox k j))

def jetResidualCap (i : Fin 18) : ℤ :=
  (List.ofFn fun j => max (jetResidualBox i j).upper (-(jetResidualBox i j).lower)).sum

def jetInverseCap (i : Fin 18) : ℤ :=
  (List.ofFn fun j => |jetMinorInverseInt i j|).sum

private theorem finIntSum {n : ℕ} (f : Fin n → ℤ) : (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,Fin.sum_univ_succ,ih]

private theorem jetResidualBox_sound {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses jetMinorScale t)
    (h : ∀ i j, jetMinorEntryCheck i j = true) (i j : Fin 18) :
    (jetResidualBox i j).Encloses jetMinorScale ((1-jetMinorApproxInverse*selectedJetMinor t) i j) := by
  have hdiag :
      (Interval.encloseRational jetMinorScale (if i=j then 1 else 0) 1).Encloses jetMinorScale
        ((1 : Matrix (Fin 18) (Fin 18) ℝ) i j) := by
    have hh := Interval.encloses_rational jetMinorScale (if i=j then 1 else 0) 1 (by decide)
    by_cases hij : i=j <;> simpa [hij,Matrix.one_apply] using hh
  apply Interval.encloses_sub hdiag
  rw [Matrix.mul_apply]
  apply sumJetIntervals_sound
  intro k
  have hInv : (inverseEntryBox i k).Encloses jetMinorScale (jetMinorApproxInverse i k) := by
    convert Interval.encloses_rational jetMinorScale (jetMinorInverseInt i k) (10^35)
      (by positivity) using 1
    norm_num [inverseEntryBox,jetMinorApproxInverse]
  exact Interval.encloses_mul jetMinorScale_pos hInv (jetMinorEntry_sound ht k j (h k j))

private theorem jetResidual_norm {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses jetMinorScale t)
    (h : ∀ i j, jetMinorEntryCheck i j = true)
    (hR : ∀ i, jetResidualCap i * 10^30 ≤ jetMinorScale) (i : Fin 18) :
    ∑ j, |(1-jetMinorApproxInverse*selectedJetMinor t) i j| ≤ 1/(10^30 : ℝ) := by
  have hs : (0 : ℝ) < jetMinorScale := by exact_mod_cast jetMinorScale_pos
  let cap := fun j : Fin 18 => max (jetResidualBox i j).upper (-(jetResidualBox i j).lower)
  have hh (j : Fin 18) :
      (jetMinorScale : ℝ)*|(1-jetMinorApproxInverse*selectedJetMinor t) i j| ≤ cap j := by
    have hb := jetResidualBox_sound ht h i j
    simp only [cap,Int.cast_max,Int.cast_neg]
    rw [← abs_of_pos hs,← abs_mul,abs_le]
    exact ⟨(neg_le_neg (le_max_right _ _)).trans (by simpa only [neg_neg] using hb.1),
      hb.2.trans (le_max_left _ _)⟩
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sum]
  calc
    _ ≤ ∑ j, (cap j : ℝ) := sum_le_sum fun j _ => hh j
    _ ≤ _ := by
      rw [← Int.cast_sum]
      have H := hR i
      rw [jetResidualCap,finIntSum] at H
      have hr : ((∑ j, cap j : ℤ) : ℝ) * 10^30 ≤ jetMinorScale := by exact_mod_cast H
      rw [mul_one_div]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^30)).2 hr

private theorem jetInverse_norm (hC : ∀ i, jetInverseCap i ≤ 167 * 10^35) (i : Fin 18) :
    ∑ j, |jetMinorApproxInverse i j| ≤ (167 : ℝ) := by
  have h := hC i
  rw [jetInverseCap,finIntSum] at h
  simp only [jetMinorApproxInverse,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10^35),
    ← sum_div]
  have h' : ∑ j, |(jetMinorInverseInt i j : ℝ)| ≤ 167 * 10^35 := by exact_mod_cast h
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 10^35)).2 h'

attribute [local irreducible] selectedJetMinor jetMinorApproxInverse

theorem selectedJetMinor_from_residual {t : Fin 3 → ℝ}
    (ht : jetMinorParameterBox.Encloses jetMinorScale t)
    (h : ∀ i j, jetMinorEntryCheck i j = true)
    (hR : ∀ i, jetResidualCap i * 10^30 ≤ jetMinorScale)
    (hC : ∀ i, jetInverseCap i ≤ 167 * 10^35) :
    Function.Injective (fun x => selectedJetMinor t *ᵥ x) := by
  change Function.Injective (selectedJetMinor t).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  change selectedJetMinor t *ᵥ x = 0 at hx
  have hh := ContactMinor.residual_estimate (n := 17) (A := selectedJetMinor t)
    (C := jetMinorApproxInverse) (jetInverse_norm hC) (jetResidual_norm ht h hR) x
  rw [hx, ContactMinor.maxAbs_zero, mul_zero] at hh
  have hp : (0 : ℝ) < 1-1/(10^30 : ℝ) := by norm_num
  exact ContactMinor.maxAbs_eq_zero (le_antisymm
    (nonpos_of_mul_nonpos_right hh hp) (ContactMinor.maxAbs_nonneg _))

end Tridisk.FreeCoordinate
