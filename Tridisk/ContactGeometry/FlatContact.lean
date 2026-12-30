import Tridisk.ContactGeometry.FlatAngularBounds
import Tridisk.ContactGeometry.FlatVarianceLift
import Tridisk.ContactGeometry.RadialContactSlopes

/-! Pinned bounds at a completely flat or nearly flat normalized torus
contact. The Hessian is expressed by all directional angular second
derivatives; its quadratic-form bound is the self-adjoint norm bound. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial FiniteMoments
open scoped ENNReal

private theorem singleAngularFrequency_le (i : Fin 3) (k l : Fin 10) :
    |tridiskAngularFrequency (coordinateDirection i) k -
      tridiskAngularFrequency (coordinateDirection i) l| ≤ 2 := by
  simp only [angularFrequency_single]
  have hk' : (tridiskQuadraticExponent k i : ℝ) ≤ 2 := by exact_mod_cast tridiskQuadraticExponent_le_two k i
  have hl' : (tridiskQuadraticExponent l i : ℝ) ≤ 2 := by exact_mod_cast tridiskQuadraticExponent_le_two l i
  rw [abs_le]
  have hk0 : 0 ≤ (tridiskQuadraticExponent k i : ℝ) := by positivity
  have hl0 : 0 ≤ (tridiskQuadraticExponent l i : ℝ) := by positivity
  constructor <;> linarith

private theorem pairAngularFrequency_le (i j : Fin 3) (k l : Fin 10) :
    |tridiskAngularFrequency (coordinateDirection i+coordinateDirection j) k -
      tridiskAngularFrequency (coordinateDirection i+coordinateDirection j) l| ≤ 4 ∧
    |tridiskAngularFrequency (coordinateDirection i-coordinateDirection j) k -
      tridiskAngularFrequency (coordinateDirection i-coordinateDirection j) l| ≤ 4 := by
  have h (a : Fin 10) (b : Fin 3) : (tridiskQuadraticExponent a b : ℝ) ≤ 2 := by
    exact_mod_cast tridiskQuadraticExponent_le_two a b
  have hnn (a : Fin 10) (b : Fin 3) : 0 ≤ (tridiskQuadraticExponent a b : ℝ) := by positivity
  simp only [angularFrequency_add, angularFrequency_sub, angularFrequency_single, abs_le]
  constructor <;> constructor <;> linarith [h k i,h k j,h l i,h l j,
    hnn k i,hnn k j,hnn l i,hnn l j]

private theorem coordDirection_mem01 (i k : Fin 3) :
    coordinateDirection i k = 0 ∨ coordinateDirection i k = 1 := by
  by_cases h : k=i <;> simp [coordinateDirection,h]

private theorem pairDirection_mem01 (i j k : Fin 3) (hij : i ≠ j) :
    (coordinateDirection i+coordinateDirection j) k = 0 ∨
      (coordinateDirection i+coordinateDirection j) k = 1 := by
  by_cases hi : k=i
  · subst k
    simp [coordinateDirection,hij]
  · by_cases hj : k=j
    · subst k
      simp [coordinateDirection,hi]
    · simp [coordinateDirection,hi,hj]

private theorem exactFlat_imaginary_zero
    (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic (fun j => (b j : ℂ)) A)‖ ≤ 1)
    (hcurv : ∀ v, realQuadraticForm (contactCurvatureMatrix b A) v = 0) :
    ∀ i j, (A i j).im = 0 := by
  let V (i j : Fin 3) := (A i j).im
  have hV (i j : Fin 3) : V i j = V j i := congrArg Complex.im (hA i j)
  have hcube (v : Fin 3 → ℝ) (F : ℝ)
      (hF : ∀ k l, |tridiskAngularFrequency v k-tridiskAngularFrequency v l| ≤ F) :
      contactCubicForm b V v = 0 := by
    apply flatContact_cubic_eq_zero (100*F^4/24) _ (by positivity)
    · intro t ht
      simpa only [hcurv v, mul_zero, zero_mul, sub_zero] using
        (angularContact_cubicTaylor_upper b A hA h v F hF t ht).1
    · intro t ht
      simpa only [hcurv v, mul_zero, zero_mul, sub_zero] using
        (angularContact_cubicTaylor_upper b A hA h v F hF t ht).2
  have hpure (i : Fin 3) : (1-b i)*V i i = 0 := by
    simpa only [contactCubicForm_single] using hcube _ 2 (singleAngularFrequency_le i)
  have hmixed (i j : Fin 3) (hij : i ≠ j) :
      (1-2*b i)*V i j-b j*V i i = 0 := by
    have hp := hcube (coordinateDirection i+coordinateDirection j) 4
      (fun k l => (pairAngularFrequency_le i j k l).1)
    have hm := hcube (coordinateDirection i-coordinateDirection j) 4
      (fun k l => (pairAngularFrequency_le i j k l).2)
    linarith [contactCubicForm_pairDifference b V hV i j hij,hpure j]
  have hsign (v : Fin 3 → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
      |realQuadraticForm V v| ≤ |(∑ i, b i*v i)-1|/2 := by
    simpa only [add_zero] using contactSignProbe b A v hv h 0 le_rfl (by simp [hcurv v])
  have hsingle (i : Fin 3) : |V i i| ≤ |b i-1|/2 := by
    simpa [realQuadraticForm_single,coordinateDirection,mul_ite] using
      hsign (coordinateDirection i) (coordDirection_mem01 i)
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      |V i i+2*V i j+V j j| ≤ |b i+b j-1|/2 := by
    simpa [realQuadraticForm_pair V hV i j hij, Pi.add_apply, mul_add,
      Finset.sum_add_distrib,coordinateDirection,mul_ite] using
        hsign (coordinateDirection i+coordinateDirection j) (pairDirection_mem01 i j · hij)
  exact flatContact_imaginary_eq_zero b V hpure hmixed hsingle hpair hV

private theorem nearlyFlat_imaginary_bounds
    (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i)
    (hweight : ∀ i, b i ∈ Set.Icc (0 : ℝ) 2)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic (fun j => (b j : ℂ)) A)‖ ≤ 1)
    (hcurv : ∀ v, |realQuadraticForm (contactCurvatureMatrix b A) v| ≤ (1/10^18)*(∑ i, (v i)^2)) :
    (∀ i, |(A i i).im| ≤ 80/10^6) ∧ (∀ i j, i ≠ j → |(A i j).im| ≤ 64/10^4) := by
  let K := contactCurvatureMatrix b A
  let V (i j : Fin 3) := (A i j).im
  have hV (i j : Fin 3) : V i j = V j i := congrArg Complex.im (hA i j)
  have hsingleK (i : Fin 3) : realQuadraticForm K (coordinateDirection i) ≤ 1/10^18 := by
    have h := (le_abs_self _).trans (hcurv (coordinateDirection i))
    simpa [coordinateDirection_sq] using h
  have hpairK (i j : Fin 3) (hij : i ≠ j) :
      realQuadraticForm K (coordinateDirection i+coordinateDirection j) ≤ 2/10^18 ∧
      realQuadraticForm K (coordinateDirection i-coordinateDirection j) ≤ 2/10^18 := by
    have hs := pairDirection_sq i j hij
    constructor
    · have hb := (le_abs_self _).trans (hcurv (coordinateDirection i+coordinateDirection j))
      rw [hs.1] at hb
      linarith only [hb]
    · have hb := (le_abs_self _).trans (hcurv (coordinateDirection i-coordinateDirection j))
      rw [hs.2] at hb
      linarith only [hb]
  have hpure (i : Fin 3) : |(1-b i)*V i i| ≤ 12/10^9 := by
    rw [← contactCubicForm_single]
    apply nearFlatContact_pureCubicEstimate _ _ (hsingleK i)
    · intro t ht
      convert (angularContact_cubicTaylor_upper b A hA h (coordinateDirection i) 2
        (singleAngularFrequency_le i) t ht).1 using 1; norm_num
    · intro t ht
      convert (angularContact_cubicTaylor_upper b A hA h (coordinateDirection i) 2
        (singleAngularFrequency_le i) t ht).2 using 1; norm_num
  have hpairC (v : Fin 3 → ℝ) (hv : realQuadraticForm K v ≤ 2/10^18)
      (hf : ∀ k l, |tridiskAngularFrequency v k-tridiskAngularFrequency v l| ≤ 4) :
      |contactCubicForm b V v| ≤ 66/10^9 := by
    apply nearFlatContact_pairCubicEstimate _ _ hv
    · intro t ht
      convert (angularContact_cubicTaylor_upper b A hA h v 4 hf t ht).1 using 1; norm_num
    · intro t ht
      convert (angularContact_cubicTaylor_upper b A hA h v 4 hf t ht).2 using 1; norm_num
  have hmixed (i j : Fin 3) (hij : i ≠ j) :
      |(1-2*b i)*V i j-b j*V i i| ≤ 78/10^9 := by
    have hp := hpairC _ (hpairK i j hij).1 (fun k l => (pairAngularFrequency_le i j k l).1)
    have hm := hpairC _ (hpairK i j hij).2 (fun k l => (pairAngularFrequency_le i j k l).2)
    have hp' : |contactCubicForm b V (coordinateDirection i + coordinateDirection j)| ≤ 66*(1/10^9) := by
      simpa only [div_eq_mul_inv,one_mul] using hp
    have hm' : |contactCubicForm b V (coordinateDirection i - coordinateDirection j)| ≤ 66*(1/10^9) := by
      simpa only [div_eq_mul_inv,one_mul] using hm
    have hq' : |(1-b j)*V j j| ≤ 12*(1/10^9) := by
      simpa only [div_eq_mul_inv,one_mul] using hpure j
    simpa only [div_eq_mul_inv,one_mul] using flatContact_mixedCubicEstimate _ _ _ _ (1/10^9)
      (contactCubicForm_pairDifference b V hV i j hij).symm hp' hm' hq' 
  have hsign (v : Fin 3 → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1)
      (hK : realQuadraticForm K v ≤ 2/10^18) :
      |realQuadraticForm V v| ≤ |(∑ i, b i*v i)-1|/2+1/10^9 :=
    contactSignProbe b A v hv h (1/10^9) (by norm_num) (by linarith)
  have hsingle (i : Fin 3) : |V i i| ≤ |b i-1|/2+1/10^9 := by
    simpa [realQuadraticForm_single,coordinateDirection,mul_ite] using
      hsign (coordinateDirection i) (coordDirection_mem01 i) (by linarith [hsingleK i])
  have hpair (i j : Fin 3) (hij : i ≠ j) :
      |V i i+2*V i j+V j j| ≤ |b i+b j-1|/2+1/10^9 := by
    simpa [realQuadraticForm_pair V hV i j hij, Pi.add_apply, mul_add,
      Finset.sum_add_distrib,coordinateDirection,mul_ite] using
      hsign (coordinateDirection i+coordinateDirection j) (pairDirection_mem01 i j · hij) (hpairK i j hij).1
  have hdiag := nearFlatContact_imaginary_diagonal b V hpure hsingle
  exact ⟨hdiag, nearFlatContact_imaginary_offDiagonal b V hweight hdiag hmixed hpair hV⟩

noncomputable def angularHessianDirections (p : Polynomial 3) (z : Fin 3 → ℂ) (v : Fin 3 → ℝ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => ‖eval
    (fun j => z j * exp (((t*v j : ℝ):ℂ)*I)) p‖^2) 0

theorem angularHessianDirections_centered (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (v : Fin 3 → ℝ) :
    angularHessianDirections (centeredQuadratic (fun i => (b i : ℂ)) A) (fun _ => 1) v =
      -4 * realQuadraticForm (contactCurvatureMatrix b A) v := by
  let g := contactAngularJet (fun i => (b i : ℂ)) A v
  have hg (m : ℕ) : iteratedDeriv m (g 0) = g m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [iteratedDeriv_succ, hm]
      funext t
      exact (hasDerivAt_contactAngularJet _ _ v m t).deriv
  rw [angularHessianDirections, show
    (fun t : ℝ => ‖eval (fun j => (1 : ℂ)* exp (((t*v j : ℝ):ℂ)*I))
          (centeredQuadratic (fun i => (b i : ℂ)) A)‖^2) = g 0 by
        ext t
        simp [g,contactAngularJet_zero],
     hg 2]
  exact contactAngularJet_two b A v

private theorem flatContact_radialData (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1) :
    ∃ (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ),
      (∀ i j, A i j = A j i) ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ 2 ∧
      p = centeredQuadratic (fun i => (b i : ℂ)) A := by
  obtain ⟨b,A,hA,rfl⟩ := exists_centeredQuadratic_of_contact p hp h0
  obtain ⟨hb, hpos, hsum⟩ := centeredQuadratic_at_contact_radialSlope b A h
  refine ⟨fun i => (b i).re, A, hA, hpos, hsum, ?_⟩
  congr 1
  funext i
  apply Complex.ext <;> simp [hb i]

private theorem contactVariance_error (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (i j : Fin 3) :
    ((b i*b j - if i=j then b i else 0)/2 : ℝ) +
      ((contactCurvatureMatrix b A i j : ℝ) : ℂ)+I*((A i j).im : ℂ) = A i j := by
  apply Complex.ext <;> simp [contactCurvatureMatrix,add_re,add_im,mul_re,mul_im]

private theorem contactCurvatureMatrix_symm (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (i j : Fin 3) :
    contactCurvatureMatrix b A i j = contactCurvatureMatrix b A j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · have hji : j ≠ i := fun he => hij he.symm
    simp [contactCurvatureMatrix,hij,hji,hA i j,mul_comm (b i)]

theorem flatContact_freeCertificate_normalized (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (hH : ∀ v, angularHessianDirections p (fun _ => 1) v = 0) :
    ∃ Q : Polynomial 4, Q.IsHomogeneous 2 ∧ pinLift Q = p ∧ schurAglerNorm Q ≤ 1 := by
  obtain ⟨b,A,hA,hpos,hsum,rfl⟩ := flatContact_radialData p hp h0 h
  let K := contactCurvatureMatrix b A
  have hK (i j : Fin 3) : K i j = K j i := contactCurvatureMatrix_symm b A hA i j
  have hc (v : Fin 3 → ℝ) : realQuadraticForm K v = 0 := by
    have hh := hH v
    rw [angularHessianDirections_centered] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have hKzero (i j : Fin 3) : K i j = 0 := by
    have h' := contactCurvature_entry_le K hK 0 (by simp [hc]) i j
    exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))
  have hV := exactFlat_imaginary_zero b A hA (fun z => h ⟨z.val,torus_subset_closedPolydisk _ z.property⟩) hc
  have he (i j : Fin 3) : (((b i*b j - if i=j then b i else 0)/2 : ℝ) : ℂ) = A i j := by
    have hKi : contactCurvatureMatrix b A i j = 0 := hKzero i j
    simpa [hKi,hV i j] using contactVariance_error b A i j
  let E : Fin 3 → Fin 3 → ℂ := fun _ _ => 0
  refine ⟨contactVarianceLift b E, contactVarianceLift_homogeneous _ _, ?_, ?_⟩
  · simp only [pin_contactVarianceLift,E,add_zero,he]
  · have hh := contactVarianceLift_schurAgler_le b E hpos hsum
    simpa only [E,norm_zero,Finset.sum_const_zero,mul_zero,add_zero,ENNReal.ofReal_one] using hh

theorem nearFlatContact_freeCertificate_normalized (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (hH : ∀ v, |angularHessianDirections p (fun _ => 1) v| ≤ (4/10^18)*(∑ i, (v i)^2)) :
    ∃ Q : Polynomial 4, Q.IsHomogeneous 2 ∧ pinLift Q = p ∧
      schurAglerNorm Q < ENNReal.ofReal (1155/1000) := by
  obtain ⟨b,A,hA,hpos,hsum,rfl⟩ := flatContact_radialData p hp h0 h
  let K := contactCurvatureMatrix b A
  have hK (i j : Fin 3) : K i j = K j i := contactCurvatureMatrix_symm b A hA i j
  have hc (v : Fin 3 → ℝ) : |realQuadraticForm K v| ≤ (1/10^18)*(∑ i, (v i)^2) := by
    have hh := hH v
    rw [angularHessianDirections_centered,abs_mul,abs_of_nonpos (by norm_num : (-4:ℝ) ≤ 0)] at hh
    linarith only [hh]
  have hKbound := contactCurvature_entry_le K hK (1/10^18) hc
  have hweight (i : Fin 3) : b i ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨hpos i,(Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)).trans hsum⟩
  have hV := nearlyFlat_imaginary_bounds b A hA hweight
    (fun z => h ⟨z.val,torus_subset_closedPolydisk _ z.property⟩) hc
  let E (i j : Fin 3) : ℂ := (K i j : ℂ) + I*((A i j).im : ℂ)
  have hnorm (i j : Fin 3) : ‖E i j‖ ≤ 1/10^18 + |(A i j).im| := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,E]
    linarith [hKbound i j]
  have hdiag (i : Fin 3) : ‖E i i‖ ≤ 1/10^18+80/10^6 := by
    linarith [hnorm i i,hV.1 i]
  have hoff (i j : Fin 3) (hij : i ≠ j) : ‖E i j‖ ≤ 1/10^18+64/10^4 := by
    linarith [hnorm i j,hV.2 i j hij]
  let eBound (i j : Fin 3) : ℝ := 1/10^18 + if i=j then 80/10^6 else 64/10^4
  have hEB (i j : Fin 3) : ‖E i j‖ ≤ eBound i j := by
    by_cases hij : i=j
    · subst j
      simpa [eBound] using hdiag i
    · simpa [eBound,hij] using hoff i j hij
  have hsumE : 1+4*(∑ i, ∑ j, ‖E i j‖) < (1155/1000 : ℝ) := by
    calc
      _ ≤ 1+4*(∑ i, ∑ j, eBound i j) := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEB i j
      _ < _ := by
        norm_num [eBound,Fin.sum_univ_succ, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hbase := contactVarianceLift_schurAgler_le b E hpos hsum
  have he (i j : Fin 3) : (((b i*b j - if i=j then b i else 0)/2 : ℝ) : ℂ)+E i j = A i j := by
    dsimp only [E]
    rw [← add_assoc]
    exact contactVariance_error b A i j
  refine ⟨contactVarianceLift b E,contactVarianceLift_homogeneous _ _,?_,
    hbase.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsumE)⟩
  simp only [pin_contactVarianceLift,he]

theorem pinnedNorm_flatContact_normalized (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (hH : ∀ v, angularHessianDirections p (fun _ => 1) v = 0) :
    pinnedNorm 2 p ≤ 1 := by
  obtain ⟨Q,hQ,hpin,hnorm⟩ := flatContact_freeCertificate_normalized p hp h0 h hH
  rw [← hpin]
  exact (pinnedNorm_two_le_of_homogeneous_pin Q hQ).trans hnorm

theorem pinnedNorm_nearlyFlatContact_normalized (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (hH : ∀ v, |angularHessianDirections p (fun _ => 1) v| ≤ (4/10^18)*(∑ i, (v i)^2)) :
    pinnedNorm 2 p < ENNReal.ofReal (1155/1000) := by
  obtain ⟨Q,hQ,hpin,hnorm⟩ := nearFlatContact_freeCertificate_normalized p hp h0 h hH
  rw [← hpin]
  exact (pinnedNorm_two_le_of_homogeneous_pin Q hQ).trans_lt hnorm

end Tridisk.ContactGeometry

