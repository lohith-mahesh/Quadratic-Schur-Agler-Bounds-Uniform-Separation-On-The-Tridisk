import Tridisk.Certificates.TriangleDerivativeChecks
import Tridisk.Foundations.Constants

/-! Identify the jet fields in the rectangle tests with the derivatives of
the scalar functions used in the triangle argument. Denominators are
proved nonzero on open neighborhoods of the closed test domains. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

open Set Filter
open scoped Topology

noncomputable def probeK : ℝ := (Real.sqrt 13 - 3) / 4

noncomputable def probeF (h a d : ℝ) : ℝ :=
  let u := (d + a * h) / (1 - h ^ 2)
  2 * Real.sqrt (2 * probeK - probeK ^ 2) * (a + h * d) *
      (h + a * probeK - u * probeK * (h + 2 * a)) /
      (h ^ 2 + 2 * h * a * probeK + 2 * a ^ 2 * probeK) -
    2 * probeK * (d - a ^ 2 - (d + a * h) ^ 2 / (1 - h ^ 2))

noncomputable def probeMass (x ε : ℝ) : ℝ :=
  1/3 + ε/32 - (4 + 2 * Real.sqrt 13) * x - 128 * x ^ 2

noncomputable def probeG (x ε : ℝ) : ℝ :=
  let m := (1 - ε) / 3
  probeF (m - 2 * x) (m + x) (probeMass x ε)

private noncomputable def jetX (x : ℝ) : TwoJet ℝ := ⟨x, 1, 0, 0, 0, 0⟩
private noncomputable def jetY (y : ℝ) : TwoJet ℝ := ⟨y, 0, 1, 0, 0, 0⟩

noncomputable def probeFJet (a h d : ℝ) : TwoJet ℝ :=
  realF (jetX h) (TwoJet.const a) (jetY d)

noncomputable def probeGJet (x ε : ℝ) : TwoJet ℝ := realG (jetX x) (jetY ε)

private theorem realF_value (h a d : TwoJet ℝ) :
    (realF h a d).value = probeF h.value a.value d.value := by
  simp only [realF, probeF, probeK, TwoJet.value, TwoJet.add, TwoJet.const, TwoJet.mul,
    TwoJet.neg, TwoJet.recip, Int.cast_one, Int.cast_ofNat, div_eq_mul_inv, pow_two]
  congr 1; ring

@[simp] theorem probeFJet_value (a h d : ℝ) : (probeFJet a h d).value = probeF h a d :=
  realF_value _ _ _

private noncomputable def gM (ε : ℝ) : TwoJet ℝ :=
  ((TwoJet.const (1 : ℝ)).add (jetY ε).neg).mul (TwoJet.const (3 : ℝ)).recip

private noncomputable def gD (x ε : ℝ) : TwoJet ℝ :=
  let δ := (jetY ε).mul (TwoJet.const (32 : ℝ)).recip
  (((TwoJet.const (1 / 3)).add δ).add
    (((TwoJet.const (4 + 2 * Real.sqrt 13)).mul (jetX x)).neg)).add
      ((((TwoJet.const (128 : ℝ)).mul (jetX x)).mul (jetX x)).neg)

private theorem probeGJet_eq (x ε : ℝ) :
    probeGJet x ε =
      realF ((gM ε).add (((TwoJet.const 2).mul (jetX x)).neg))
        ((gM ε).add (jetX x)) (gD x ε) := by
  simp only [probeGJet, realG, gM, gD, Int.cast_one, Int.cast_ofNat]

private theorem gM_value (ε : ℝ) : (gM ε).value = (1 - ε) / 3 := by
  simp [gM, jetY, TwoJet.add, TwoJet.const, TwoJet.mul, TwoJet.neg,
    TwoJet.recip, sub_eq_add_neg, div_eq_mul_inv]

private theorem gD_value (x ε : ℝ) : (gD x ε).value = probeMass x ε := by
  simp only [gD, jetX, jetY, TwoJet.add, TwoJet.const, TwoJet.mul, TwoJet.neg,
    TwoJet.recip, probeMass, sub_eq_add_neg, div_eq_mul_inv, pow_two]
  ring

@[simp] theorem probeGJet_value (x ε : ℝ) : (probeGJet x ε).value = probeG x ε := by
  rw [probeGJet_eq, realF_value]
  simp [probeG, gM_value, gD_value, jetX, TwoJet.add, TwoJet.const, TwoJet.mul,
    TwoJet.neg, sub_eq_add_neg]

private theorem probeK_pos : 0 < probeK := by
  unfold probeK
  linarith [sqrtThirteen_bounds.1]

private theorem first_denominator_ne {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    1 - h ^ 2 ≠ 0 := by
  intro heq
  have hh2 : h ^ 2 < 1 ^ 2 := (sq_lt_sq₀ hh.1.le zero_le_one).2 hh.2
  linarith

private theorem second_denominator_ne {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    h ^ 2 + 2 * probeK * h * a + 2 * probeK * a ^ 2 ≠ 0 := by
  have hk := probeK_pos
  positivity

theorem probeFJet_valid {a h d : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    TwoJet.ValidAt (probeFJet a) h d := by
  apply realF_valid (TwoJet.validAt_x h d) (TwoJet.validAt_const a h d)
    (TwoJet.validAt_y h d) (first_denominator_ne hh)
  exact second_denominator_ne hh.1 ha

/-- An open rectangle slightly larger than all the rectangles used for G. -/
def goodG (x ε : ℝ) : Prop :=
  x ∈ Ioo (-13 / 1000 : ℝ) (7 / 1000) ∧ ε ∈ Ioo (-1 / 1000 : ℝ) (36 / 1000)

theorem probeGJet_valid {x ε : ℝ} (h : goodG x ε) :
    TwoJet.ValidAt probeGJet x ε := by
  have hc (r : ℝ) := TwoJet.validAt_const r x ε
  have hx := TwoJet.validAt_x x ε
  have he := TwoJet.validAt_y x ε
  have hm := ((hc 1).add he.neg).mul ((hc 3).recip (by norm_num [TwoJet.const]))
  have hδ := he.mul ((hc 32).recip (by norm_num [TwoJet.const]))
  have hd := (((hc (1 / 3)).add hδ).add (((hc (4 + 2 * Real.sqrt 13)).mul hx).neg)).add
    ((((hc 128).mul hx).mul hx).neg)
  have hh : (1 - ε)/3 - 2*x ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨by linarith [h.1.1, h.1.2, h.2.1, h.2.2],
      by linarith [h.1.1, h.1.2, h.2.1, h.2.2]⟩
  have ha : 0 < (1 - ε)/3 + x := by linarith [h.1.1, h.2.2]
  have hv := realF_valid (hm.add ((hc 2).mul hx).neg) (hm.add hx) hd
    (by simpa [TwoJet.add, TwoJet.mul, TwoJet.neg, TwoJet.const, gM_value, jetX, sub_eq_add_neg]
      using first_denominator_ne hh)
    (by simpa [TwoJet.add, TwoJet.mul, TwoJet.neg, TwoJet.const, gM_value, jetX,
      probeK, sub_eq_add_neg] using second_denominator_ne hh.1 ha)
  change TwoJet.ValidAt (fun u v => probeGJet u v) x ε
  simpa only [probeGJet_eq, gM, gD, jetX, jetY] using hv

theorem hasDerivAt_probeF_h {a h d : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    HasDerivAt (fun u => probeF u a d) (probeFJet a h d).dx h := by
  simpa using (probeFJet_valid (d := d) hh ha).dx

theorem hasDerivAt_probeF_d {a h d : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    HasDerivAt (fun u => probeF h a u) (probeFJet a h d).dy d := by
  simpa using (probeFJet_valid (d := d) hh ha).dy

theorem hasDerivAt_probeG_x {x ε : ℝ} (h : goodG x ε) :
    HasDerivAt (fun u => probeG u ε) (probeGJet x ε).dx x := by
  simpa using (probeGJet_valid h).dx

theorem hasDerivAt_probeG_ε {x ε : ℝ} (h : goodG x ε) :
    HasDerivAt (probeG x) (probeGJet x ε).dy ε := by
  simpa using (probeGJet_valid h).dy

theorem hasDerivAt_probeG_xx {x ε : ℝ} (h : goodG x ε) :
    HasDerivAt (deriv (fun u => probeG u ε)) (probeGJet x ε).dxx x := by
  apply (probeGJet_valid h).dxx.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h.1] with u hu
  exact (hasDerivAt_probeG_x ⟨hu, h.2⟩).deriv

theorem hasDerivAt_probeG_xε {x ε : ℝ} (h : goodG x ε) :
    HasDerivAt (fun e => deriv (fun u => probeG u e) x) (probeGJet x ε).dxy ε := by
  apply (probeGJet_valid h).dxy.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h.2] with e he
  exact (hasDerivAt_probeG_x ⟨h.1, he⟩).deriv

end Tridisk.Certificates.TriangleDerivativeChecks
