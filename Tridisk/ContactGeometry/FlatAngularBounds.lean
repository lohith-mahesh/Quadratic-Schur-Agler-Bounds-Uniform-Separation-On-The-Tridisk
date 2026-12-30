import Tridisk.ContactGeometry.CenteredAngularJets
import Tridisk.ContactGeometry.FlatContactProbes
import Tridisk.ContactGeometry.FlatCoefficientEstimates
import Mathlib.Tactic.LinearCombination

/-! Single-axis and two-axis probes for completely flat and nearly flat
contacts. The fourth-derivative estimate uses only the ten monomials and
their individual scalar coefficient bounds. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial

def coordinateDirection (i : Fin 3) (j : Fin 3) : ℝ := if j=i then 1 else 0

theorem angularFrequency_single (i : Fin 3) (k : Fin 10) :
    tridiskAngularFrequency (coordinateDirection i) k = (tridiskQuadraticExponent k i : ℝ) := by
  unfold tridiskAngularFrequency coordinateDirection
  simp [mul_ite]

theorem angularFrequency_add (u v : Fin 3 → ℝ) (k : Fin 10) :
    tridiskAngularFrequency (u + v) k =
      tridiskAngularFrequency u k + tridiskAngularFrequency v k := by
  simp [tridiskAngularFrequency, mul_add, Finset.sum_add_distrib]

theorem angularFrequency_sub (u v : Fin 3 → ℝ) (k : Fin 10) :
    tridiskAngularFrequency (u - v) k =
      tridiskAngularFrequency u k - tridiskAngularFrequency v k := by
  simp [tridiskAngularFrequency, mul_sub, Finset.sum_sub_distrib]

theorem angularFrequency_neg (v : Fin 3 → ℝ) (k : Fin 10) :
    tridiskAngularFrequency (-v) k = -tridiskAngularFrequency v k := by
  simp [tridiskAngularFrequency]

theorem realQuadraticForm_neg (K : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    realQuadraticForm K (-v) = realQuadraticForm K v := by
  simp [realQuadraticForm]

theorem contactCubicForm_neg (b : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    contactCubicForm b V (-v) = -contactCubicForm b V v := by
  simp [contactCubicForm, realQuadraticForm_neg, neg_mul]
  ring

theorem realQuadraticForm_single (K : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    realQuadraticForm K (coordinateDirection i) = K i i := by
  simp [realQuadraticForm, coordinateDirection, mul_ite]

theorem realQuadraticForm_pair (K : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ i j, K i j = K j i) (i j : Fin 3) (hij : i ≠ j) :
    realQuadraticForm K (coordinateDirection i + coordinateDirection j) =
        K i i + 2*K i j + K j j ∧
      realQuadraticForm K (coordinateDirection i - coordinateDirection j) =
        K i i - 2*K i j + K j j := by
  fin_cases i <;> fin_cases j <;>
    simp [coordinateDirection, realQuadraticForm, Fin.sum_univ_succ,
      ← hK 0 1, ← hK 0 2, ← hK 1 2] at hij ⊢ <;>
    constructor <;> ring

theorem coordinateDirection_sq (i : Fin 3) :
    (∑ k, (coordinateDirection i k)^2) = 1 := by
  simp [coordinateDirection, ite_pow]

theorem pairDirection_sq (i j : Fin 3) (hij : i ≠ j) :
    (∑ k, ((coordinateDirection i + coordinateDirection j) k)^2) = 2 ∧
      (∑ k, ((coordinateDirection i - coordinateDirection j) k)^2) = 2 := by
  have hcross (k : Fin 3) : coordinateDirection i k * coordinateDirection j k = 0 := by
    by_cases hi : k=i
    · have hj : k ≠ j := fun he => hij (hi.symm.trans he)
      simp [coordinateDirection,hi,hj,hij]
    · simp [coordinateDirection,hi]
  have hp (k : Fin 3) : ((coordinateDirection i + coordinateDirection j) k)^2 =
      (coordinateDirection i k)^2 + (coordinateDirection j k)^2 := by
    simp only [Pi.add_apply,add_sq',mul_assoc,hcross,mul_zero,add_zero]
  have hm (k : Fin 3) : ((coordinateDirection i - coordinateDirection j) k)^2 =
      (coordinateDirection i k)^2 + (coordinateDirection j k)^2 := by
    simp only [Pi.sub_apply,sub_eq_add_neg,add_sq',neg_sq,mul_neg,mul_assoc,hcross,
      mul_zero,neg_zero,add_zero]
  simp only [hp,hm,Finset.sum_add_distrib,coordinateDirection_sq]
  norm_num

theorem contactCubicForm_single (b : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    contactCubicForm b V (coordinateDirection i) = (1-b i)*V i i := by
  simp [contactCubicForm, realQuadraticForm_single, coordinateDirection, ite_pow, mul_ite]
  ring

theorem contactCubicForm_pairDifference (b : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (hV : ∀ i j, V i j = V j i) (i j : Fin 3) (hij : i ≠ j) :
    contactCubicForm b V (coordinateDirection i + coordinateDirection j) -
      contactCubicForm b V (coordinateDirection i - coordinateDirection j) =
        2*(((1-2*b i)*V i j-b j*V i i)+(1-b j)*V j j) := by
  fin_cases i <;> fin_cases j <;>
    simp [coordinateDirection, contactCubicForm, realQuadraticForm,
      Fin.sum_univ_succ, ← hV 0 1, ← hV 0 2, ← hV 1 2] at hij ⊢ <;> ring

theorem contactCurvature_entry_le (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (μ : ℝ) (hμ : ∀ v : Fin 3 → ℝ, |realQuadraticForm K v| ≤ μ*(∑ i, (v i)^2))
    (i j : Fin 3) : |K i j| ≤ μ := by
  by_cases hij : i = j
  · subst j
    simpa only [realQuadraticForm_single, coordinateDirection_sq, mul_one] using hμ (coordinateDirection i)
  · have hpair := realQuadraticForm_pair K hK i j hij
    have hs := pairDirection_sq i j hij
    have hp := hμ (coordinateDirection i + coordinateDirection j)
    have hm := hμ (coordinateDirection i - coordinateDirection j)
    rw [hpair.1, hs.1] at hp
    rw [hpair.2, hs.2] at hm
    have ht := abs_add_le (K i i + 2*K i j + K j j) (-(K i i - 2*K i j + K j j))
    rw [show K i i + 2*K i j + K j j + -(K i i - 2*K i j + K j j) =
      4*K i j by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_neg] at ht
    linarith

theorem contactSignProbe (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (hv : ∀ i, v i = 0 ∨ v i = 1)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic (fun i => (b i : ℂ)) A)‖ ≤ 1)
    (e : ℝ) (he : 0 ≤ e)
    (hcurv : realQuadraticForm (contactCurvatureMatrix b A) v / 2 ≤ e^2) :
    |realQuadraticForm (fun i j => (A i j).im) v| ≤ |(∑ i, b i*v i)-1|/2+e := by
  let B := ∑ i, b i*v i
  let K := contactCurvatureMatrix b A
  let V (i j : Fin 3) := (A i j).im
  let z : Torus 3 := ⟨fun i => ((1-2*v i : ℝ):ℂ), fun i => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    rcases hv i with hi | hi <;> norm_num [hi]⟩
  let p := centeredQuadratic (fun i => (b i : ℂ)) A
  have hs (i : Fin 3) : (v i)^2 = v i := by
    rcases hv i with hi | hi <;> simp [hi]
  have hRe : (eval z.val p).re = -1+2*(B-1)^2+4*realQuadraticForm K v := by
    simp [p,z,eval_centeredQuadratic,B,K,contactCurvatureMatrix,realQuadraticForm,
      Fin.sum_univ_succ, add_re, sub_re, mul_re, mul_im]
    nlinarith [hs 0, hs 1, hs 2, congrArg (fun x => b 0*x) (hs 0),
      congrArg (fun x => b 1*x) (hs 1), congrArg (fun x => b 2*x) (hs 2)]
  have hIm : (eval z.val p).im = 4*realQuadraticForm V v := by
    simp [p,z,eval_centeredQuadratic,V,realQuadraticForm,
      Fin.sum_univ_succ, add_im, sub_im, mul_im, mul_re]
    ring
  have hNorm : normSq (eval z.val p) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) (h z)
  rw [Complex.normSq_apply,hRe,hIm, ← pow_two, ← pow_two] at hNorm
  exact flatContact_signEstimate B _ _ e he hcurv hNorm

theorem angularContact_cubicTaylor_upper (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic (fun i => (b i : ℂ)) A)‖ ≤ 1)
    (v : Fin 3 → ℝ) (F : ℝ)
    (hfreq : ∀ i j, |tridiskAngularFrequency v i-tridiskAngularFrequency v j| ≤ F)
    (t : ℝ) (ht : 0 < t) :
    let K := realQuadraticForm (contactCurvatureMatrix b A) v
    let c := contactCubicForm b (fun i j => (A i j).im) v
    (1-2*K*t^2+2*c*t^3 ≤ 1+(100*F^4/24)*t^4) ∧
      (1-2*K*t^2-2*c*t^3 ≤ 1+(100*F^4/24)*t^4) := by
  let g (v : Fin 3 → ℝ) := contactAngularJet (fun i => (b i : ℂ)) A v
  have h0 (v : Fin 3 → ℝ) : g v 0 0 = 1 := by
    dsimp only [g]
    rw [contactAngularJet_zero]
    simp [eval_centeredQuadratic]
  have hval (v : Fin 3 → ℝ) : g v 0 t ≤ 1 := by
    dsimp only [g]
    rw [contactAngularJet_zero]
    let z : Torus 3 := ⟨fun j => exp (((t*v j : ℝ):ℂ)*I), fun _ => norm_exp_ofReal_mul_I _⟩
    exact pow_le_one₀ (norm_nonneg _) (h z)
  have hcoef : ∑ i, ‖ordinaryCenteredCoefficients (fun j => (b j : ℂ)) A i‖ ≤ 10 := by
    calc
      _ ≤ ∑ (_ : Fin 10), (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        ordinaryCenteredCoefficients_norm_le_of_torus_bound _ _ h i
      _ = _ := by simp
  have hbound (v : Fin 3 → ℝ)
      (hf : ∀ i j, |tridiskAngularFrequency v i-tridiskAngularFrequency v j| ≤ F) :
      1-2*realQuadraticForm (contactCurvatureMatrix b A) v*t^2 +
        2*contactCubicForm b (fun i j => (A i j).im) v*t^3 ≤ 1+(100*F^4/24)*t^4 := by
    have hf' (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) t) : |g v 4 x| ≤ 100*F^4 := by
      simpa only [g,contactAngularJet,show (10:ℝ)^2 = 100 by norm_num] using
        angularNormSquareJet_four_bound _ _ x F 10 hcoef hf
    have htaylor := cubicTaylor_remainder (g v) (100*F^4) t ht
      (fun m x => hasDerivAt_contactAngularJet _ _ v m x) hf'
    have hn := neg_le_of_abs_le htaylor
    have h1 : g v 1 0 = 0 := contactAngularJet_one_at_maximum _ _ _ h
    have h2 : g v 2 0 = _ := contactAngularJet_two b A v
    have h3 : g v 3 0 = _ := contactAngularJet_three b A hA v
    rw [h0 v, h1, h2, h3] at hn
    linarith only [hn,hval v]
  constructor
  · exact hbound v hfreq
  · have hneg (i j : Fin 10) :
        |tridiskAngularFrequency (-v) i-tridiskAngularFrequency (-v) j| ≤ F := by
      simpa only [angularFrequency_neg, neg_sub_neg] using hfreq j i
    have hh := hbound (-v) hneg
    rw [realQuadraticForm_neg, contactCubicForm_neg] at hh
    linarith only [hh]

end Tridisk.ContactGeometry

