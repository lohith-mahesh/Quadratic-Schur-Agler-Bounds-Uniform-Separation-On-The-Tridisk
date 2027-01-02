import Tridisk.Foundations.TorusMaximum
import Tridisk.FiniteMoments.PinnedConvergence
import Tridisk.Homogeneous.EquilateralPolynomial
import Tridisk.Foundations.CoordinateChanges
import Tridisk.Foundations.Constants
import Tridisk.ContactGeometry.QuadraticCoefficientSpace
import Tridisk.Foundations.TorusCoefficientBound
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
namespace Tridisk.ContactGeometry

open scoped ENNReal Topology
open Set Filter MvPolynomial FiniteMoments

private abbrev Circle := {z : ℂ // ‖z‖ = 1}

private noncomputable def cayleyPoint (t : ℝ) : ℂ :=
  ⟨(1-t^2)/(1+t^2), (2*t)/(1+t^2)⟩

private theorem cayleyPoint_norm (t : ℝ) : ‖cayleyPoint t‖ = 1 := by
  have ht : 0 < 1+t^2 := by positivity
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change ((1-t^2)/(1+t^2))*((1-t^2)/(1+t^2)) + ((2*t)/(1+t^2))*((2*t)/(1+t^2)) = 1^2
  field_simp
  ring

private noncomputable def signedCayley (b : Bool) (t : ℝ) : Circle :=
  if b then ⟨-cayleyPoint t, by rw [norm_neg, cayleyPoint_norm]⟩
       else ⟨cayleyPoint t, cayleyPoint_norm t⟩

private theorem continuous_signedCayley (b : Bool) : Continuous (signedCayley b) := by
  have h : Continuous cayleyPoint := by
    have hd (t : ℝ) : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have h₁ : Continuous (fun t : ℝ => (1-t^2)/(1+t^2)) :=
      (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2)) hd
    have h₂ : Continuous (fun t : ℝ => (2*t)/(1+t^2)) :=
      (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2)) hd
    have he (t : ℝ) : cayleyPoint t =
      (((1-t^2)/(1+t^2) : ℝ) : ℂ) + (((2*t)/(1+t^2) : ℝ) : ℂ)*Complex.I := by
      apply Complex.ext <;> simp only [cayleyPoint, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
    rw [funext he]
    exact (Complex.continuous_ofReal.comp h₁).add ((Complex.continuous_ofReal.comp h₂).mul continuous_const)
  cases b
  · exact h.subtype_mk _
  · exact h.neg.subtype_mk _

private theorem exists_signedCayley (z : Circle) : ∃ b t, signedCayley b t = z := by
  by_cases hz : z.val = -1
  · refine ⟨true, 0, Subtype.ext ?_⟩
    rw [hz]
    unfold signedCayley cayleyPoint
    apply Complex.ext <;> norm_num
  have hc : z.val.re*z.val.re + z.val.im*z.val.im = 1 := by
    have he := Complex.sq_norm z.val
    rw [z.property, one_pow, Complex.normSq_apply] at he
    exact he.symm
  have hne : 1+z.val.re ≠ 0 := by
    intro h
    have hr : z.val.re = -1 := by linarith
    have hi : z.val.im = 0 := by nlinarith [hc]
    exact hz (Complex.ext (by simpa using hr) (by simpa using hi))
  refine ⟨false, z.val.im/(1+z.val.re), Subtype.ext ?_⟩
  change cayleyPoint (z.val.im/(1+z.val.re)) = z.val
  let a : ℝ := 1+z.val.re
  let t : ℝ := z.val.im/a
  have ha : a ≠ 0 := hne
  have ha2 : a^2+z.val.im^2 = 2*a := by dsimp [a]; nlinarith [hc]
  have ht : 1+t^2 = 2/a := by
    dsimp [t]
    field_simp [ha]
    nlinarith only [ha2]
  change cayleyPoint t = z.val
  apply Complex.ext
  · change (1-t^2)/(1+t^2) = z.val.re
    rw [show 1-t^2 = 2-(1+t^2) by ring, ht]
    field_simp [ha]
    dsimp [a]
    ring
  · change (2*t)/(1+t^2) = z.val.im
    rw [ht]
    dsimp [t]
    field_simp [ha]


private theorem dense_signedCayley :
    DenseRange (fun v : Bool × ℚ => signedCayley v.1 (v.2 : ℝ)) := by
  intro z
  obtain ⟨b,t,rfl⟩ := exists_signedCayley z
  have h := mem_closure_image (continuous_signedCayley b).continuousAt (Rat.denseRange_cast t)
  refine closure_mono ?_ h
  rintro _ ⟨x,⟨r,rfl⟩,rfl⟩
  exact ⟨(b,r),rfl⟩

/-- A Gaussian-rational torus sampling point, given by signed rational Cayley parameters. -/
noncomputable def rationalExteriorPoint (u : Fin 3 → Bool × ℚ) : Torus 3 :=
  ⟨fun i => (signedCayley (u i).1 ((u i).2 : ℝ)).val,
    fun i => (signedCayley (u i).1 ((u i).2 : ℝ)).property⟩

theorem dense_rationalExteriorPoint : DenseRange rationalExteriorPoint := by
  let g : (Fin 3 → Circle) → Torus 3 := fun v => ⟨fun i => (v i).val, fun i => (v i).property⟩
  have hg : Continuous g := (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  have hs : Function.Surjective g := fun z => ⟨fun i => ⟨z.val i,z.property i⟩, rfl⟩
  exact hs.denseRange.comp (DenseRange.piMap fun _ : Fin 3 => dense_signedCayley) hg

private theorem finite_of_exterior_cover {X ι : Type*} [TopologicalSpace X] [Inhabited ι]
    {K : Set X} (hK : IsCompact K) (test : ι → X → ℝ) (B : ℕ → X → ℝ)
    (c : ℝ) (hTest : ∀ z, Continuous (test z))
    (hB : ∀ n, IsOpen {x | B n x < c})
    (hAnti : ∀ x ⦃m n⦄, m ≤ n → B n x ≤ B m x)
    (hCover : ∀ x ∈ K, (∃ z, 1 < test z x) ∨ (∃ n, B n x < c)) :
    ∃ (n : ℕ) (J : Finset ι), ∀ x ∈ K, (∀ z ∈ J, test z x ≤ 1) → B n x < c := by
  classical
  let U : ι ⊕ ℕ → Set X :=
    Sum.elim (fun z => {x | 1 < test z x}) (fun n => {x | B n x < c})
  have hU (i : ι ⊕ ℕ) : IsOpen (U i) := by
    cases i with
    | inl z => exact isOpen_lt continuous_const (hTest z)
    | inr n => exact hB n
  have hh : K ⊆ ⋃ i, U i := by
    intro x hx
    rcases hCover x hx with ⟨z,hz⟩ | ⟨n,hn⟩
    · exact mem_iUnion.mpr ⟨Sum.inl z, hz⟩
    · exact mem_iUnion.mpr ⟨Sum.inr n, hn⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hh
  let toN : ι ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) id
  let toZ : ι ⊕ ℕ → ι := Sum.elim id (fun _ => default)
  refine ⟨t.sup toN, t.image toZ, ?_⟩
  intro x hx hTests
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hi', hxi⟩ := mem_iUnion.mp hi
  cases i with
  | inl z =>
    have hz : z ∈ t.image toZ := Finset.mem_image.mpr ⟨Sum.inl z, hi', rfl⟩
    exact (not_lt_of_ge (hTests z hz) hxi).elim
  | inr n =>
    exact (hAnti x (show n ≤ t.sup toN from Finset.le_sup (f := toN) hi')).trans_lt hxi



variable {X : Type*} [TopologicalSpace X]

private theorem continuous_family_polynomialVector (p : X → Polynomial 3)
    (hcoeff : ∀ m, Continuous fun x => (p x).coeff m) (N : ℕ) :
    Continuous fun x => polynomialVector N (p x) := by
  apply continuous_pi
  intro a
  simpa only [polynomialVector_apply] using hcoeff (Finsupp.equivFunOnFinite.symm a.val)

private theorem continuous_family_gramEnergy (p : X → Polynomial 3)
    (hcoeff : ∀ m, Continuous fun x => (p x).coeff m) (N : ℕ) :
    Continuous fun q : X × Gram 3 N => gramEnergy q.2 (polynomialVector N (p q.1)) := by
  classical
  let V := fun a : DegreeBall 3 N => fun q : X × Gram 3 N => polynomialVector N (p q.1) a
  have hV (a : DegreeBall 3 N) : Continuous (V a) :=
    ((continuous_apply a).comp (continuous_family_polynomialVector p hcoeff N)).comp continuous_fst
  have hG (a b : DegreeBall 3 N) : Continuous fun q : X × Gram 3 N => q.2 a b :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  unfold gramEnergy
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun a _ => ?_)
  exact (hV a).star.mul (continuous_finset_sum _ fun b _ => (hG a b).mul (hV b))

private theorem isOpen_pinned_sublevel (p : X → Polynomial 3)
    (hcoeff : ∀ m, Continuous fun x => (p x).coeff m) (N : ℕ) (c : ℝ) :
    IsOpen {x | (pinnedNorm N (p x)).toReal < c} := by
  have hpinned (x : X) :
      (pinnedNorm N (p x)).toReal < c ↔
      ∀ G, IsPinnedGram G → Real.sqrt (gramEnergy G (polynomialVector N (p x))) < c := by
    constructor
    · intro hx G hG
      have h := ENNReal.toReal_mono (pinnedNorm_ne_top N (p x)) (pinnedMoment_le_pinnedNorm hG (p x))
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (pinnedMomentVector hG (p x))),
        pinnedMomentVector_norm_sq hG (p x)] at h
      exact h.trans_lt hx
    · intro h
      obtain ⟨G,hG,hGE⟩ := pinnedNorm_attains N (p x)
      rw [hGE, ENNReal.toReal_ofReal (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (pinnedMomentVector hG (p x))),
        pinnedMomentVector_norm_sq hG (p x)]
      exact h G hG
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hC : Continuous fun q : X × Gram 3 N => Real.sqrt (gramEnergy q.2 (polynomialVector N (p q.1))) :=
    Real.continuous_sqrt.comp (continuous_family_gramEnergy p hcoeff N)
  have hEvent := (pinnedGrams_compact (d := 3) (N := N)).eventually_forall_of_forall_eventually
    (P := fun y G => Real.sqrt (gramEnergy G (polynomialVector N (p y))) < c)
    (x₀ := x) (fun G hG => hC.continuousAt.eventually_lt continuousAt_const ((hpinned x).mp hx G hG))
  exact hEvent.mono fun y hY => (hpinned y).mpr hY


/-- Compactness turns pointwise strict exclusion into a single cutoff and a
finite set of rational torus tests.  The hypotheses are local to the compact
candidate set; no conjectural global estimate is asserted. -/
private theorem finite_rational_exterior_of_pointwise {K : Set X} (hK : IsCompact K)
    (p : X → Polynomial 3) (hp : ∀ x, (p x).totalDegree ≤ 2)
    (hcoeff : ∀ m, Continuous fun x => (p x).coeff m)
    (hEval : ∀ z : Torus 3, Continuous fun x => eval z.val (p x))
    (c : ℝ)
    (hPoint : ∀ x ∈ K, polydiskNorm (p x) ≤ 1 →
      ∃ N : ℕ, 3 ≤ N ∧ (pinnedNorm N (p x)).toReal < c) :
    ∃ (N : ℕ), 3 ≤ N ∧ ∃ J : Finset (Fin 3 → Bool × ℚ),
      ∀ x ∈ K, (∀ z ∈ J, ‖eval (rationalExteriorPoint z).val (p x)‖ ≤ 1) →
        (pinnedNorm N (p x)).toReal < c := by
  let test := fun z x => ‖eval (rationalExteriorPoint z).val (p x)‖
  let B := fun n x => (pinnedNorm (n+3) (p x)).toReal
  have hTests z : Continuous (test z) := (hEval _).norm
  have hOpen n : IsOpen {x | B n x < c} := isOpen_pinned_sublevel p hcoeff (n+3) c
  have hAnti (x : X) ⦃m n : ℕ⦄ (hmn : m ≤ n) : B n x ≤ B m x :=
    ENNReal.toReal_mono (pinnedNorm_ne_top _ _)
      (pinnedNorm_antitone (p x) (by omega) ((hp x).trans (by omega)))
  have hCover (x : X) (hx : x ∈ K) :
      (∃ z, 1 < test z x) ∨ (∃ n, B n x < c) := by
    by_cases hs : polydiskNorm (p x) ≤ 1
    · obtain ⟨N,hN,hpN⟩ := hPoint x hx hs
      exact Or.inr ⟨N-3, by simpa only [B, Nat.sub_add_cancel hN] using hpN⟩
    · left
      have hgt := lt_of_not_ge hs
      obtain ⟨w,hw⟩ := exists_torus_norming_point (p x)
      rw [polydiskNorm_eq_torusNorm, hw, ← ENNReal.ofReal_one] at hgt
      have hreal : 1 < ‖eval w.val (p x)‖ :=
        lt_of_not_ge fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hgt
      have hO : IsOpen {z : Torus 3 | 1 < ‖eval z.val (p x)‖} :=
        isOpen_lt continuous_const (((continuous_scalar_eval (p x)).comp continuous_subtype_val).norm)
      exact dense_rationalExteriorPoint.exists_mem_open hO ⟨w,hreal⟩
  obtain ⟨n,J,hJ⟩ := finite_of_exterior_cover hK test B c hTests hOpen hAnti hCover
  exact ⟨n+3, by omega, J, hJ⟩


/-- The pointwise consequence of the pinned inverse-square error estimate. -/
private theorem pinned_exterior_pointwise (p : Polynomial 3) (c : ℝ)
    (hSA : (schurAglerNorm p).toReal < c)
    (hApprox : ∀ n : ℕ, 3 ≤ n →
      (pinnedNorm n p).toReal - (schurAglerNorm p).toReal ≤
        (Real.pi / (n : ℝ))^2 * (schurAglerNorm p).toReal) :
    ∃ n : ℕ, 3 ≤ n ∧ (pinnedNorm n p).toReal < c := by
  have hlim : Tendsto (fun n : ℕ =>
      (Real.pi / (n : ℝ)) ^ 2 * (schurAglerNorm p).toReal) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat Real.pi).pow 2).mul_const
      (schurAglerNorm p).toReal
  have hEv : ∀ᶠ n : ℕ in atTop,
      (Real.pi / (n : ℝ))^2 * (schurAglerNorm p).toReal < c - (schurAglerNorm p).toReal :=
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hSA))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hEv
  let n := max M 3
  have hn : 3 ≤ n := le_max_right _ _
  have hRate := hApprox n hn
  have hSmall := hM n (le_max_left _ _)
  exact ⟨n, hn, by linarith⟩

private theorem sa_strict_of_normalized_orbit_exclusion (p : Polynomial 3)
    (hunit : polydiskNorm p ≤ 1)
    (hsharp : schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p)
    (heq : polydiskNorm p = 1 → schurAglerNorm p ≠ ENNReal.ofReal gamma) :
    (schurAglerNorm p).toReal < gamma := by
  have hg : ENNReal.ofReal gamma ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr gamma_pos
  have hn : schurAglerNorm p ≤ ENNReal.ofReal gamma := hsharp.trans (by
    simpa only [mul_one] using
      (mul_le_mul_left' hunit (ENNReal.ofReal gamma)))
  have hlt : schurAglerNorm p < ENNReal.ofReal gamma := by
    apply lt_of_le_of_ne hn
    intro hsa
    apply heq _ hsa
    apply le_antisymm hunit
    by_contra! hlt
    have hstrict := (ENNReal.mul_lt_mul_left hg ENNReal.ofReal_ne_top).mpr hlt
    rw [mul_one] at hstrict
    exact (not_lt_of_ge (hsa ▸ hsharp)) hstrict
  have h := (ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)
      ENNReal.ofReal_ne_top).mpr hlt
  simpa [ENNReal.toReal_ofReal gamma_pos.le] using h



/-- The normalized optimizer orbit is checked by the caller at scalar norm one.
This predicate has the same defining formula as the homogeneous theorem's
orbit, without importing its numerical certificates. -/
def ExteriorEquilateralOrbit (p : Polynomial 3) : Prop :=
  ∃ (c : ℂ) (r : Fin 3 → ℂ), c ≠ 0 ∧ (∀ j, ‖r j‖ = 1) ∧
    p = C c * coordinateScale r equilateralPolynomial

/-- Conditional §8 exterior exclusion, uniform in the moment cutoff.  If
the conjectured unrestricted sharp inequality and its stated normalized
equality-orbit classification hold, every compact coefficient exterior
disjoint from that orbit is rejected by finitely many Gaussian-rational
scalar samples and one pinned Gram bound.  Both contact branches are subsets
of this exterior and need no extra hypotheses for the conditional result. -/
theorem conditional_finite_exterior_certificate
    {K : Set TridiskQuadraticCoefficients} (hK : IsCompact K)
    (hExterior : ∀ a ∈ K, polydiskNorm (quadraticCoefficientPolynomial a) = 1 →
      ¬ ExteriorEquilateralOrbit (quadraticCoefficientPolynomial a))
    (hSharp : ∀ p : Polynomial 3, p.totalDegree ≤ 2 →
      schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p)
    (hEq : ∀ p : Polynomial 3, p.totalDegree ≤ 2 → polydiskNorm p = 1 →
      schurAglerNorm p = ENNReal.ofReal gamma → ExteriorEquilateralOrbit p) :
    ∃ (N : ℕ), 3 ≤ N ∧ ∃ J : Finset (Fin 3 → Bool × ℚ),
      ∀ a ∈ K, (∀ z ∈ J, ‖eval (rationalExteriorPoint z).val (quadraticCoefficientPolynomial a)‖ ≤ 1) →
        ∀ M ≥ N, (pinnedNorm M (quadraticCoefficientPolynomial a)).toReal < gamma := by
  let p := quadraticCoefficientPolynomial
  have hDeg (a : TridiskQuadraticCoefficients) : (p a).totalDegree ≤ 2 :=
    quadraticCoefficientPolynomial_degree a
  have hC (m : Fin 3 →₀ ℕ) : Continuous fun a => (p a).coeff m :=
    ((lcoeff ℂ m).comp p).continuous_of_finiteDimensional
  have hE (z : Torus 3) : Continuous fun a => eval z.val (p a) :=
    ((aeval z.val).toLinearMap.comp p).continuous_of_finiteDimensional
  have hP (a : TridiskQuadraticCoefficients) (ha : a ∈ K) (hu : polydiskNorm (p a) ≤ 1) :
      ∃ N : ℕ, 3 ≤ N ∧ (pinnedNorm N (p a)).toReal < gamma := by
    apply pinned_exterior_pointwise (p a) gamma
    · apply sa_strict_of_normalized_orbit_exclusion (p a) hu (hSharp _ (hDeg a))
      exact fun hs hsa => hExterior a ha hs (hEq _ (hDeg a) hs hsa)
    · exact fun N hN => (pinnedMoment_relative_error hN (p a) (hDeg a)).2
  obtain ⟨N,hN,J,hJ⟩ := finite_rational_exterior_of_pointwise hK p hDeg hC hE gamma hP
  refine ⟨N,hN,J,?_⟩
  intro a ha hTests M hNM
  have h := pinnedNorm_antitone (p a) hNM ((hDeg a).trans (by omega))
  exact (ENNReal.toReal_mono (pinnedNorm_ne_top _ _) h).trans_lt (hJ a ha hTests)

/-- Apply the conditional certificate outside any open collar containing the
entire equilateral orbit.  The coefficient box is a sound outer constraint:
every scalar-normalized quadratic belongs to it. -/
theorem conditional_finite_exterior_of_collar
    (U : Set TridiskQuadraticCoefficients) (hU : IsOpen U)
    (hOrbit : ∀ a : TridiskQuadraticCoefficients,
      polydiskNorm (quadraticCoefficientPolynomial a) = 1 → ExteriorEquilateralOrbit (quadraticCoefficientPolynomial a) → a ∈ U)
    (hSharp : ∀ p : Polynomial 3, p.totalDegree ≤ 2 →
      schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p)
    (hEq : ∀ p : Polynomial 3, p.totalDegree ≤ 2 → polydiskNorm p = 1 →
      schurAglerNorm p = ENNReal.ofReal gamma → ExteriorEquilateralOrbit p) :
    ∃ (N : ℕ), 3 ≤ N ∧ ∃ J : Finset (Fin 3 → Bool × ℚ),
      ∀ a : TridiskQuadraticCoefficients, a ∉ U → (∀ i, ‖a i‖ ≤ 1) →
        (∀ z ∈ J, ‖eval (rationalExteriorPoint z).val (quadraticCoefficientPolynomial a)‖ ≤ 1) →
        ∀ M ≥ N, (pinnedNorm M (quadraticCoefficientPolynomial a)).toReal < gamma := by
  let B : Set TridiskQuadraticCoefficients := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let K := B ∩ Uᶜ
  have hK : IsCompact K := hB.inter_right hU.isClosed_compl
  have hExt (a : TridiskQuadraticCoefficients) (ha : a ∈ K)
      (hu : polydiskNorm (quadraticCoefficientPolynomial a) = 1) :
      ¬ ExteriorEquilateralOrbit (quadraticCoefficientPolynomial a) :=
    fun horbit => ha.2 (hOrbit a hu horbit)
  obtain ⟨N,hN,J,hJ⟩ := conditional_finite_exterior_certificate hK hExt hSharp hEq
  refine ⟨N,hN,J,?_⟩
  intro a hUa hCoeff
  apply hJ a
  refine ⟨Set.mem_pi.mpr ?_, hUa⟩
  intro i _
  simpa [Metric.mem_closedBall, dist_zero_right] using hCoeff i

/-- Scalar-normalized coefficients obey the finite test's compact outer box. -/
theorem exterior_coeff_box_of_scalar_unit (a : TridiskQuadraticCoefficients)
    (ha : polydiskNorm (quadraticCoefficientPolynomial a) ≤ 1) :
    ∀ i, ‖a i‖ ≤ 1 := by
  intro i
  have h := coefficient_norm_le_torusNorm_toReal
    (quadraticCoefficientPolynomial a) (quadraticExponentFinsupp i)
  rw [coeff_quadraticCoefficientPolynomial, ← polydiskNorm_eq_torusNorm] at h
  refine h.trans ?_
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha


/-- Every scalar-normalized exterior polynomial passes the finite torus samples. Thus a
strict cutoff bound established by a finite exterior solver is sound for
the actual operator norm, not just for the moment relaxation. -/
theorem finite_exterior_certificate_sound
    {K : Set TridiskQuadraticCoefficients} {N : ℕ} (hN : 2 ≤ N)
    (J : Finset (Fin 3 → Bool × ℚ))
    (hCert : ∀ a ∈ K, (∀ z ∈ J, ‖eval (rationalExteriorPoint z).val
      (quadraticCoefficientPolynomial a)‖ ≤ 1) →
      (pinnedNorm N (quadraticCoefficientPolynomial a)).toReal < gamma)
    (a : TridiskQuadraticCoefficients) (ha : a ∈ K)
    (hu : polydiskNorm (quadraticCoefficientPolynomial a) ≤ 1) :
    schurAglerNorm (quadraticCoefficientPolynomial a) < ENNReal.ofReal gamma := by
  let p := quadraticCoefficientPolynomial a
  have hs (z : Fin 3 → Bool × ℚ) : ‖eval (rationalExteriorPoint z).val p‖ ≤ 1 := by
    have ht : ENNReal.ofReal ‖eval (rationalExteriorPoint z).val p‖ ≤ 1 :=
      (le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val p‖) (rationalExteriorPoint z)).trans
        ((torusNorm_le_polydiskNorm p).trans hu)
    rw [← ENNReal.ofReal_one] at ht
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ht
  have hPinned := hCert a ha (fun z _ => hs z)
  have ht : pinnedNorm N p < ENNReal.ofReal gamma :=
    (ENNReal.toReal_lt_toReal (pinnedNorm_ne_top N p) ENNReal.ofReal_ne_top).mp
      (by simpa [ENNReal.toReal_ofReal gamma_pos.le] using hPinned)
  exact (schurAglerNorm_le_pinnedNorm p
    ((quadraticCoefficientPolynomial_degree a).trans hN)).trans_lt ht

/-- Explicit finite-matrix infeasibility form of a strict pinned cutoff. -/
theorem pinned_exterior_energy_strict {N : ℕ} (p : Polynomial 3)
    (h : (pinnedNorm N p).toReal < gamma) (G : Gram 3 N) (hG : IsPinnedGram G) :
    gramEnergy G (polynomialVector N p) < gamma^2 := by
  have hMoment := ENNReal.toReal_mono (pinnedNorm_ne_top N p) (pinnedMoment_le_pinnedNorm hG p)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hMoment
  rw [← pinnedMomentVector_norm_sq hG p]
  exact (sq_lt_sq₀ (norm_nonneg _) gamma_pos.le).mpr (hMoment.trans_lt h)

end Tridisk.ContactGeometry
