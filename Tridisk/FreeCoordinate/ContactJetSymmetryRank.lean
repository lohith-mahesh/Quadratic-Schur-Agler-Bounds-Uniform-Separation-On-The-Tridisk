import Tridisk.FreeCoordinate.ContactSymmetrySpaces
import Tridisk.FreeCoordinate.ContactJetMatrix

/-! # Rank defect of the four-contact five-jet map at the symmetric base -/

namespace Tridisk.FreeCoordinate

open scoped BigOperators ComplexConjugate

noncomputable section

private def jetSwap (x : Fin 3 → ℂ) : Fin 3 → ℂ := ![x 1,x 0,-x 2]
private def jetConj (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun j => conj (x j)

private def swapColumn : Equiv.Perm (Fin 10) where
  toFun := ![0,2,1,3,5,4,6,7,9,8]
  invFun := ![0,2,1,3,5,4,6,7,9,8]
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

private def swapColumnSign : Fin 10 → ℂ := ![1,1,1,-1,1,1,1,1,-1,-1]
private def swapRow : Fin 5 → Fin 5 := ![0,1,3,2,4]
private def conjRowSign : Fin 5 → ℂ := ![1,-1,-1,-1,-1]

private theorem peakDatum_swap (x : Fin 3 → ℂ) :
    peakDatumValue (jetSwap x) = peakDatumValue x := by
  unfold peakDatumValue
  change pinnedValue (manuscriptCoefficients 22) (x 1) (x 0) (-x 2) / 1000 = _
  rw [manuscriptPinned_swap_negate]

private theorem peakDatum_conj (x : Fin 3 → ℂ) :
    peakDatumValue (jetConj x) = conj (peakDatumValue x) := by
  unfold peakDatumValue
  simp only [jetConj, manuscriptPinned_conj, map_div₀, map_ofNat]

private theorem jetMonomial_swap (x : Fin 3 → ℂ) (j : Fin 10) :
    contactJetMonomial (jetSwap x) j = swapColumnSign j * contactJetMonomial x (swapColumn j) := by
  fin_cases j <;>
    simp [contactJetMonomial, jetSwap, swapColumn, swapColumnSign, mul_comm]

private theorem jetMonomial_conj (x : Fin 3 → ℂ) (j : Fin 10) :
    contactJetMonomial (jetConj x) j = conj (contactJetMonomial x j) := by
  fin_cases j <;> simp [contactJetMonomial, jetConj]

private theorem swapDegree₀ (j : Fin 10) :
    contactJetDegree j 0 = contactJetDegree (swapColumn j) 1 := by
  fin_cases j <;> rfl

private theorem swapDegree₁ (j : Fin 10) :
    contactJetDegree j 1 = contactJetDegree (swapColumn j) 0 := by
  fin_cases j <;> rfl

private theorem swapDegree₂ (j : Fin 10) :
    contactJetDegree j 2 = contactJetDegree (swapColumn j) 2 := by
  fin_cases j <;> rfl

private theorem peakJetRow_swap (x : Fin 3 → ℂ) (r : Fin 5) (j : Fin 10) :
    peakJetRow (jetSwap x) r j = swapColumnSign j * peakJetRow x (swapRow r) (swapColumn j) := by
  rw [peakJetRow_formula, peakJetRow_formula, peakDatum_swap, jetMonomial_swap]
  fin_cases r <;> simp [swapRow]
  · ring
  · ring
  · rw [swapDegree₀ j]; ring
  · rw [swapDegree₁ j]; ring
  · rw [swapDegree₂ j]; ring

private theorem peakJetRow_conj (x : Fin 3 → ℂ) (r : Fin 5) (j : Fin 10) :
    peakJetRow (jetConj x) r j = conjRowSign r * conj (peakJetRow x r j) := by
  rw [peakJetRow_formula, peakJetRow_formula, peakDatum_conj, jetMonomial_conj]
  fin_cases r <;> simp [conjRowSign, Complex.conj_I]

private def weightedJet (x : Fin 3 → ℂ) (r : Fin 5) (a : JetPart) : ℂ :=
  ∑ j, (a j : ℂ) * peakJetRow x r j

private theorem weightedJet_add (x : Fin 3 → ℂ) (r : Fin 5) (a b : JetPart) :
    weightedJet x r (a+b) = weightedJet x r a + weightedJet x r b := by
  simp [weightedJet, add_mul, Finset.sum_add_distrib]

private theorem weightedJet_smul (x : Fin 3 → ℂ) (r : Fin 5) (a : JetPart) (t : ℝ) :
    weightedJet x r (t • a) = (t : ℂ) * weightedJet x r a := by
  simp [weightedJet, Finset.mul_sum, mul_assoc]

private theorem weightedJet_zero (x : Fin 3 → ℂ) (r : Fin 5) :
    weightedJet x r 0 = 0 := by simp [weightedJet]

private theorem evenJetPart_swapColumn (v : Fin 6 → ℝ) (j : Fin 10) :
    (evenJetPart v j : ℂ) * swapColumnSign j = (evenJetPart v (swapColumn j) : ℂ) := by
  fin_cases j <;> simp [evenJetPart,swapColumnSign,swapColumn]

private theorem weightedJet_swap_even (x : Fin 3 → ℂ) (r : Fin 5) (v : Fin 6 → ℝ) :
    weightedJet (jetSwap x) r (evenJetPart v) = weightedJet x (swapRow r) (evenJetPart v) := by
  simp_rw [weightedJet,peakJetRow_swap,← mul_assoc,evenJetPart_swapColumn]
  exact Equiv.sum_comp swapColumn (fun j => (evenJetPart v j : ℂ) * peakJetRow x (swapRow r) j)

private theorem weightedJet_conj (x : Fin 3 → ℂ) (r : Fin 5) (a : JetPart) :
    weightedJet (jetConj x) r a = conjRowSign r * conj (weightedJet x r a) := by
  simp [weightedJet, peakJetRow_conj, map_sum, Finset.mul_sum, mul_left_comm]

/-- The real coefficient-to-jet map of the four canonical contacts.
A complex column contributes its real part on the real coefficient block
and the negative imaginary part on the imaginary block. -/
def fourContactJetMap (x : Fin 3 → ℂ) : JetCoefficients →ₗ[ℝ] (Fin 4 → Fin 5 → ℝ) where
  toFun a k r := (weightedJet (heightContact x k) r a.1).re -
    (weightedJet (heightContact x k) r a.2).im
  map_add' a b := by
    funext k r
    simp [weightedJet_add, Complex.add_re, Complex.add_im]
    ring
  map_smul' t a := by
    funext k r
    simp [weightedJet_smul, Complex.mul_re, Complex.mul_im]
    ring

theorem fourContactJetMap_apply (x : Fin 3 → ℂ) (a : JetCoefficients) (k : Fin 4) (r : Fin 5) :
    fourContactJetMap x a k r =
      ∑ j, ((peakJetRow (heightContact x k) r j).re * a.1 j -
        (peakJetRow (heightContact x k) r j).im * a.2 j) := by
  change (weightedJet _ _ a.1).re - (weightedJet _ _ a.2).im = _
  simp [weightedJet, map_sum, Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib, mul_comm]

private theorem heightContact₃ (x : Fin 3 → ℂ) :
    heightContact x 3 = jetConj (jetSwap x) := by funext j; fin_cases j <;> rfl

private theorem real_orbit_zero (x : Fin 3 → ℂ) (v : Fin 6 → ℝ)
    (h : ∀ r, (weightedJet x r (evenJetPart v)).re = 0) (k : Fin 4) (r : Fin 5) :
    (weightedJet (heightContact x k) r (evenJetPart v)).re = 0 := by
  have hb (y : Fin 3 → ℂ) (hy : ∀ r, (weightedJet y r (evenJetPart v)).re = 0) (r : Fin 5) :
      (weightedJet (jetConj y) r (evenJetPart v)).re = 0 := by
    rw [weightedJet_conj]
    fin_cases r <;> simp [conjRowSign,hy]
  fin_cases k
  · exact h r
  · change (weightedJet (jetSwap x) r (evenJetPart v)).re = 0
    rw [weightedJet_swap_even]
    exact h _
  · exact hb x h r
  · change (weightedJet (heightContact x (3 : Fin 4)) r (evenJetPart v)).re = 0
    rw [heightContact₃]
    exact hb (jetSwap x) (fun r => by rw [weightedJet_swap_even]; exact h _) r

private theorem imag_orbit_zero (x : Fin 3 → ℂ) (v : Fin 6 → ℝ)
    (h : ∀ r, (weightedJet x r (evenJetPart v)).im = 0) (k : Fin 4) (r : Fin 5) :
    (weightedJet (heightContact x k) r (evenJetPart v)).im = 0 := by
  have hb (y : Fin 3 → ℂ) (hy : ∀ r, (weightedJet y r (evenJetPart v)).im = 0) (r : Fin 5) :
      (weightedJet (jetConj y) r (evenJetPart v)).im = 0 := by
    rw [weightedJet_conj]
    fin_cases r <;> simp [conjRowSign,hy]
  fin_cases k
  · exact h r
  · change (weightedJet (jetSwap x) r (evenJetPart v)).im = 0
    rw [weightedJet_swap_even]
    exact h _
  · exact hb x h r
  · change (weightedJet (heightContact x (3 : Fin 4)) r (evenJetPart v)).im = 0
    rw [heightContact₃]
    exact hb (jetSwap x) (fun r => by rw [weightedJet_swap_even]; exact h _) r

private def realSlice (x : Fin 3 → ℂ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v r := (weightedJet x r (evenJetPart v)).re
  map_add' v w := by funext r; simp [weightedJet_add]
  map_smul' t v := by funext r; simp [weightedJet_smul, Complex.mul_re]

private def imagSlice (x : Fin 3 → ℂ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v r := (weightedJet x r (evenJetPart v)).im
  map_add' v w := by funext r; simp [weightedJet_add]
  map_smul' t v := by funext r; simp [weightedJet_smul, Complex.mul_im]

/-- The 20-by-20 real first-jet system of the symmetric four-contact orbit
has rank at most eighteen; no stationarity or floating-point assumption
enters the bound. -/
theorem fourContactJetMap_finrank_le_eighteen (x : Fin 3 → ℂ) :
    Module.finrank ℝ (LinearMap.range (fourContactJetMap x)) ≤ 18 := by
  obtain ⟨a,ha,hsa⟩ := nonzero_jetSlice_kernel (realSlice x)
  obtain ⟨b,hb,hsb⟩ := nonzero_jetSlice_kernel (imagSlice x)
  have hna : evenJetPart a ≠ 0 := fun h => ha (evenJetPart_injective (h.trans (map_zero _).symm))
  have hnb : evenJetPart b ≠ 0 := fun h => hb (evenJetPart_injective (h.trans (map_zero _).symm))
  refine jet_rank_le_of_separate_kernels (fourContactJetMap x) (evenJetPart a) (evenJetPart b) hna hnb ?_ ?_
  · funext k r
    change (weightedJet _ _ (evenJetPart a)).re - (weightedJet _ _ 0).im = 0
    have h r : (weightedJet x r (evenJetPart a)).re = 0 := congr_fun hsa r
    simp [weightedJet_zero, real_orbit_zero x a h]
  · funext k r
    change (weightedJet _ _ 0).re - (weightedJet _ _ (evenJetPart b)).im = 0
    have h r : (weightedJet x r (evenJetPart b)).im = 0 := congr_fun hsb r
    simp [weightedJet_zero, imag_orbit_zero x b h]

end

end Tridisk.FreeCoordinate
