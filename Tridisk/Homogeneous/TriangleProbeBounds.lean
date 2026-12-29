import Tridisk.Certificates.TriangleDerivativeIdentification
import Tridisk.Homogeneous.TriangleCurvature

/-! From the five exact Appendix A.2 range tests to the scalar lower
envelope used in Section 3. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

open Set Filter

set_option maxHeartbeats 1500000

/-- Semantic validity of a rectangular derivative test. -/
def TriangleTestBounds (test : Test) : Prop :=
  ∀ z, (initialBox test).Encloses scale z → JetBounds test (realJet test z)

/-- The five rectangular tests in Appendix A.2; coverage can be verified
independently of the original split order. -/
structure TriangleChecksPass : Prop where
  mono : TriangleTestBounds .monotonicity
  broad : TriangleTestBounds .broadCurvature
  inner : TriangleTestBounds .innerCurvature
  epsilon : TriangleTestBounds .epsilonSlope
  mixed : TriangleTestBounds .mixedCurvature

def hDomain : Set ℝ := Icc (321/1000) (358/1000)
def aDomain : Set ℝ := Icc (321/1000) (340/1000)
def dDomain : Set ℝ := Icc (221/1000) (468/1000)

def wide : Set ℝ := Icc (-12/1000) (6/1000)
def narrow : Set ℝ := Icc (-4/1000) (4/1000)
def epsDomain : Set ℝ := Icc 0 (35/1000)

private theorem hDomain_open {h : ℝ} (hh : h ∈ hDomain) : h ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hh.1], by linarith [hh.2]⟩

private theorem aDomain_pos {a : ℝ} (ha : a ∈ aDomain) : 0 < a := by linarith [ha.1]

private theorem goodG_of_wide {x ε : ℝ} (hx : x ∈ wide) (he : ε ∈ epsDomain) : goodG x ε :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [he.1], by linarith [he.2]⟩⟩

private theorem narrow_subset_wide : narrow ⊆ wide :=
  Icc_subset_Icc (by norm_num) (by norm_num)

private theorem zero_mem_wide : (0 : ℝ) ∈ wide := by norm_num [wide]

private theorem fJet_signs (hc : TriangleChecksPass) {h a d : ℝ}
    (hh : h ∈ hDomain) (ha : a ∈ aDomain) (hd : d ∈ dDomain) :
    (probeFJet a h d).dx < 0 ∧ 0 < (probeFJet a h d).dy := by
  change JetBounds .monotonicity (probeFJet a h d)
  exact hc.mono ![h, a, d] (initial_monotonicity_encloses hh ha hd)

private theorem probeF_antitone (hc : TriangleChecksPass) {a d : ℝ}
    (ha : a ∈ aDomain) (hd : d ∈ dDomain) :
    StrictAntiOn (fun h => probeF h a d) hDomain := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro h hh
    exact (hasDerivAt_probeF_h (d := d) (hDomain_open hh) (aDomain_pos ha)).continuousAt.continuousWithinAt
  · intro h hh
    have hh' := interior_subset hh
    rw [(hasDerivAt_probeF_h (d := d) (hDomain_open hh') (aDomain_pos ha)).deriv]
    exact (fJet_signs hc hh' ha hd).1

private theorem probeF_monotone (hc : TriangleChecksPass) {h a : ℝ}
    (hh : h ∈ hDomain) (ha : a ∈ aDomain) : StrictMonoOn (probeF h a) dDomain := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro d _
    exact (hasDerivAt_probeF_d (d := d) (hDomain_open hh) (aDomain_pos ha)).continuousAt.continuousWithinAt
  · intro d hd
    rw [(hasDerivAt_probeF_d (d := d) (hDomain_open hh) (aDomain_pos ha)).deriv]
    exact (fJet_signs hc hh ha (interior_subset hd)).2

/-- The scalar probe decreases in the alignment height and increases in
the distinguished coordinate mass on the exact monotonicity rectangle. -/
theorem probeF_compare (hc : TriangleChecksPass) {h H a d D : ℝ}
    (hh : h ∈ hDomain) (hH : H ∈ hDomain) (ha : a ∈ aDomain) (hd : d ∈ dDomain)
    (hD : D ∈ dDomain) (hle : h ≤ H) (hlt : D < d) :
    probeF H a D < probeF h a d :=
  ((probeF_monotone hc hH ha) hD hd hlt).trans_le ((probeF_antitone hc ha hd).antitoneOn hh hH hle)

private theorem gJet_wide (hc : TriangleChecksPass) {x ε : ℝ} (hx : x ∈ wide) (he : ε ∈ epsDomain) :
    18 < (probeGJet x ε).dxx := by
  change JetBounds .broadCurvature (probeGJet x ε)
  exact hc.broad ![x, ε, 0] (initial_broadCurvature_encloses hx he)

private theorem gJet_narrow (hc : TriangleChecksPass) {x ε : ℝ} (hx : x ∈ narrow) (he : ε ∈ epsDomain) :
    50 < (probeGJet x ε).dxx := by
  change JetBounds .innerCurvature (probeGJet x ε)
  exact hc.inner ![x, ε, 0] (initial_innerCurvature_encloses hx he)

private theorem gJet_eps (hc : TriangleChecksPass) {ε : ℝ} (he : ε ∈ epsDomain) :
    3/1000 < (probeGJet 0 ε).dy := by
  change JetBounds .epsilonSlope (probeGJet 0 ε)
  exact hc.epsilon ![0, ε, 0] (initial_epsilonSlope_encloses he)

private theorem gJet_mixed (hc : TriangleChecksPass) {ε : ℝ} (he : ε ∈ epsDomain) :
    -2 < (probeGJet 0 ε).dxy ∧ (probeGJet 0 ε).dxy < 2 := by
  change JetBounds .mixedCurvature (probeGJet 0 ε)
  exact hc.mixed ![0, ε, 0] (initial_mixedCurvature_encloses he)

private theorem probeG_eps_growth (hc : TriangleChecksPass) {ε : ℝ} (he : ε ∈ epsDomain) :
    probeG 0 0 + (3/1000) * ε ≤ probeG 0 ε := by
  let f (e : ℝ) := probeG 0 e - (3/1000) * e
  have hd (e : ℝ) (hm : e ∈ epsDomain) :
      HasDerivAt f ((probeGJet 0 e).dy - 3/1000) e := by
    simpa [f] using (hasDerivAt_probeG_ε (goodG_of_wide zero_mem_wide hm)).sub
      ((hasDerivAt_id e).const_mul (3/1000 : ℝ))
  have hm : MonotoneOn f epsDomain := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun e => (probeGJet 0 e).dy - 3/1000) ?_ ?_ ?_
    · exact fun e h => (hd e h).continuousAt.continuousWithinAt
    · exact fun e h => (hd e (interior_subset h)).hasDerivWithinAt
    · exact fun e h => sub_nonneg.mpr (gJet_eps hc (interior_subset h)).le
  have hz : (0 : ℝ) ∈ epsDomain := by norm_num [epsDomain]
  have h := hm hz he he.1
  dsimp [f] at h
  linarith

private theorem probeG_x_center_slope (hc : TriangleChecksPass)
    (hzero : (probeGJet 0 0).dx = 0) {ε : ℝ} (he : ε ∈ epsDomain) :
    |(probeGJet 0 ε).dx| ≤ 2 * ε := by
  let g (e : ℝ) := deriv (fun u => probeG u e) 0
  have heq (e : ℝ) (hm : e ∈ epsDomain) :
      g e = (probeGJet 0 e).dx := (hasDerivAt_probeG_x (goodG_of_wide zero_mem_wide hm)).deriv
  have hz : (0 : ℝ) ∈ epsDomain := by norm_num [epsDomain]
  have hgzero : g 0 = 0 := (heq 0 hz).trans hzero
  have hd (e : ℝ) (hm : e ∈ epsDomain) : HasDerivAt g (probeGJet 0 e).dxy e :=
    hasDerivAt_probeG_xε (goodG_of_wide zero_mem_wide hm)
  have hlo (e : ℝ) (hm : e ∈ epsDomain) :
      HasDerivAt (fun e => 2 * e + g e) (2 + (probeGJet 0 e).dxy) e := by
    simpa using ((hasDerivAt_id e).const_mul (2 : ℝ)).add (hd e hm)
  have hhi (e : ℝ) (hm : e ∈ epsDomain) :
      HasDerivAt (fun e => 2 * e - g e) (2 - (probeGJet 0 e).dxy) e := by
    simpa using ((hasDerivAt_id e).const_mul (2 : ℝ)).sub (hd e hm)
  have hmlo : MonotoneOn (fun e => 2 * e + g e) epsDomain := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun e => 2 + (probeGJet 0 e).dxy) ?_ ?_ ?_
    · exact fun e h => (hlo e h).continuousAt.continuousWithinAt
    · exact fun e h => (hlo e (interior_subset h)).hasDerivWithinAt
    · intro e h
      change 0 ≤ 2 + (probeGJet 0 e).dxy
      linarith only [(gJet_mixed hc (interior_subset h)).1]
  have hmhi : MonotoneOn (fun e => 2 * e - g e) epsDomain := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun e => 2 - (probeGJet 0 e).dxy) ?_ ?_ ?_
    · exact fun e h => (hhi e h).continuousAt.continuousWithinAt
    · exact fun e h => (hhi e (interior_subset h)).hasDerivWithinAt
    · intro e h
      exact sub_nonneg.mpr (gJet_mixed hc (interior_subset h)).2.le
  rw [← heq ε he, abs_le]
  have hlo' := hmlo hz he he.1
  have hhi' := hmhi hz he he.1
  dsimp only at hlo' hhi'
  rw [hgzero] at hlo' hhi'
  exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩

/-- Exact G envelope, conditional only on the range tests and the
two scalar center identities. -/
theorem probeG_lower (hc : TriangleChecksPass)
    (hval : probeG 0 0 = rho) (hzero : (probeGJet 0 0).dx = 0)
    {x ε : ℝ} (hx : x ∈ wide) (he : ε ∈ epsDomain) :
    rho + (3/1000) * ε - ε ^ 2 / 25 ≤ probeG x ε := by
  let f (u : ℝ) := probeG u ε
  let f₁ (u : ℝ) := deriv (fun v => probeG v ε) u
  let f₂ (u : ℝ) := (probeGJet u ε).dxx
  have hd (u : ℝ) (hu : u ∈ wide) : HasDerivAt f (f₁ u) u := by
    have h := hasDerivAt_probeG_x (goodG_of_wide hu he)
    change HasDerivAt f (deriv (fun u' => probeG u' ε) u) u
    rw [h.deriv]
    exact h
  have hdd (u : ℝ) (hu : u ∈ wide) : HasDerivAt f₁ (f₂ u) u :=
    hasDerivAt_probeG_xx (goodG_of_wide hu he)
  have h0 := probeG_x_center_slope hc hzero he
  have h0' : |f₁ 0| ≤ 2 * ε := by
    dsimp [f₁]
    rw [(hasDerivAt_probeG_x (goodG_of_wide zero_mem_wide he)).deriv]
    exact h0
  have h := triangle_curvature_global hx hd hdd (fun _ hu => (gJet_wide hc hu he).le)
    (fun _ hu => (gJet_narrow hc hu he).le) h0' he.2
  exact (sub_le_sub_right (hval ▸ probeG_eps_growth hc he) _).trans h

end Tridisk.Certificates.TriangleDerivativeChecks
