import Tridisk.ContactGeometry.TwoContactDisk
import Tridisk.ContactGeometry.DiskContactDerivative
import Tridisk.MixedDegree.HomogeneousLift

/-! The weighted phase identity at two contacts of a homogeneous lift. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial Complex
open scoped Matrix ComplexConjugate ENNReal

private theorem dotProduct_symm_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (hA : A.IsSymm) (x y : ι → ℂ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private theorem eval_quadratic_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (x : Fin d → ℂ) : eval x (quadraticPolynomial A) = x ⬝ᵥ A *ᵥ x := by
  rw [eval_quadraticPolynomial]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contact_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsSymm) (x : ι → ℂ) (i : ι) (t : ℂ) :
    let z := Function.update x i (x i * t)
    z ⬝ᵥ A *ᵥ z = x ⬝ᵥ A *ᵥ x + (2 * (x i * (A *ᵥ x) i)) * (t - 1) +
      (A i i * x i ^ 2) * (t - 1) ^ 2 := by
  intro z
  let v : ι → ℂ := Pi.single i (x i * (t - 1))
  have hz : z = x + v := by
    ext j
    by_cases h : j = i
    · subst j
      simp [z, v]
      ring
    · simp [z, v, h, Ne.symm h]
  rw [hz, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_symm_mulVec A hA x v]
  simp only [v, single_dotProduct, Matrix.mulVec_single, Pi.smul_apply, Matrix.transpose_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

theorem eval_quadratic_coordinate_slice {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsSymm) (z : Fin d → ℂ) (i : Fin d) (t : ℂ) :
    eval (Function.update z i (z i * t)) (quadraticPolynomial A) =
      eval z (quadraticPolynomial A) + (2 * (z i * (A *ᵥ z) i)) * (t-1) +
        (A i i * z i ^ 2) * (t-1)^2 := by
  simp only [eval_quadratic_dotProduct]
  exact contact_slice A hA z i t

/-- At a torus contact a symmetric quadratic has nonnegative radial
weights that sum to one; stationarity determines the phases of its rows. -/
theorem contact_radialWeights {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (x : Torus d) (h : polydiskNorm (quadraticPolynomial A) ≤ 1)
    (hn : ‖eval x.val (quadraticPolynomial A)‖ = 1) :
    ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i) = 1 ∧
      ∀ i, (A *ᵥ x.val) i = (s i : ℂ) * eval x.val (quadraticPolynomial A) * conj (x.val i) := by
  let y := eval x.val (quadraticPolynomial A)
  let a (i : Fin d) : ℂ := conj y * (x.val i * (A *ᵥ x.val) i)
  let s (i : Fin d) := (a i).re
  have hy : ‖y‖ = 1 := hn
  have hw (i : Fin d) : (a i).im = 0 ∧ 0 ≤ s i := by
    let C := conj y * (A i i * (x.val i) ^ 2)
    let B := (2 : ℂ) * a i
    have hb : ∀ t : ℂ, ‖t‖ ≤ 1 → (1 + B * (t - 1) + C * (t - 1) ^ 2).re ≤ 1 := by
      intro t ht
      let z := Function.update x.val i (x.val i * t)
      have hz : z ∈ ClosedPolydisk d := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [z, norm_mul, x.property i] using ht
        · simp [z, Function.update_of_ne hj, x.property j]
      have he := contact_slice A hA x.val i t
      change z ⬝ᵥ A *ᵥ z = _ at he
      rw [← eval_quadratic_dotProduct, ← eval_quadratic_dotProduct] at he
      have hm : conj y * eval z (quadraticPolynomial A) =
          1 + B * (t - 1) + C * (t - 1) ^ 2 := by
        rw [he]
        change conj y * (y + _ + _) = _
        calc
          _ = y * conj y + B * (t - 1) + C * (t - 1) ^ 2 := by dsimp [a, B, C]; ring
          _ = _ := by rw [mul_conj_eq_one_of_norm_one hy]
      have hbound : ‖eval z (quadraticPolynomial A)‖ ≤ 1 := by
        have hr : ENNReal.ofReal ‖eval z (quadraticPolynomial A)‖ ≤ 1 :=
          (le_iSup (fun w : ClosedPolydisk d =>
            ENNReal.ofReal ‖eval w.val (quadraticPolynomial A)‖) ⟨z, hz⟩).trans h
        rw [← ENNReal.ofReal_one] at hr
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hr
      rw [← hm]
      calc
        _ ≤ ‖conj y * eval z (quadraticPolynomial A)‖ := Complex.re_le_norm _
        _ ≤ _ := by simpa [norm_mul, hy] using hbound
    obtain ⟨hbi, hbr⟩ := diskContactDerivative C B hb
    have hbi' : 2 * (a i).im = 0 := by simpa [B, Complex.mul_im] using hbi
    have hbr' : 0 ≤ 2 * s i := by simpa [B, s, Complex.mul_re] using hbr
    exact ⟨by linarith, by linarith⟩
  have ha (i : Fin d) : a i = (s i : ℂ) := by
    apply Complex.ext <;> simp [s, (hw i).1]
  have hsum : ∑ i, (s i : ℂ) = 1 := by
    simp only [← ha, a, ← Finset.mul_sum]
    change conj y * (x.val ⬝ᵥ A *ᵥ x.val) = _
    rw [← eval_quadratic_dotProduct]
    change conj y * y = _
    rw [mul_comm, mul_conj_eq_one_of_norm_one hy]
  refine ⟨s, fun i => (hw i).2, ?_, ?_⟩
  · have hr := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hr
  · intro i
    have hx := mul_conj_eq_one_of_norm_one (x.property i)
    have hY := mul_conj_eq_one_of_norm_one hy
    rw [← ha]
    dsimp [a]
    linear_combination -((A *ᵥ x.val) i) * (hx * (y * conj y) + hY)

private theorem select_phase_coordinate {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (hA : A.IsSymm) (x z : Torus (d+1))
    (hx0 : x.val 0 = 1) (hz0 : z.val 0 = 1) (v : ℂ)
    (hv : ‖v‖ = 1) (hvi : 0 < v.im)
    (hV : v ^ 2 = eval z.val (quadraticPolynomial A) * conj (eval x.val (quadraticPolynomial A)))
    (h : polydiskNorm (quadraticPolynomial A) ≤ 1)
    (hx : ‖eval x.val (quadraticPolynomial A)‖ = 1)
    (hz : ‖eval z.val (quadraticPolynomial A)‖ = 1) :
    ∃ i : Fin d, 0 ≤ (z.val i.succ * conj (x.val i.succ) * conj v).im := by
  let X := eval x.val (quadraticPolynomial A)
  let Z := eval z.val (quadraticPolynomial A)
  let r (i : Fin (d+1)) := z.val i * conj (x.val i) * conj v
  have hV' : v ^ 2 = Z * conj X := hV
  obtain ⟨a, ha, hSa, hAx⟩ := contact_radialWeights A hA x h hx
  obtain ⟨b, hb, hSb, hAz⟩ := contact_radialWeights A hA z h hz
  have hv1 := mul_conj_eq_one_of_norm_one hv
  have hx1 := mul_conj_eq_one_of_norm_one hx
  have hleft (i : Fin (d+1)) : z.val i * (A *ᵥ x.val) i * (conj X * conj v) =
      (a i : ℂ) * r i := by
    rw [hAx]
    change z.val i * ((a i : ℂ) * X * conj (x.val i)) * (conj X * conj v) = _
    dsimp [r]
    linear_combination ((a i : ℂ) * z.val i * conj (x.val i) * conj v) * hx1
  have hright (i : Fin (d+1)) : x.val i * (A *ᵥ z.val) i * (conj X * conj v) =
      (b i : ℂ) * conj (r i) := by
    rw [hAz]
    change x.val i * ((b i : ℂ) * Z * conj (z.val i)) * (conj X * conj v) = _
    simp only [r, map_mul, Complex.conj_conj]
    calc
      _ = ((b i : ℂ) * conj (z.val i) * x.val i) * (Z * conj X) * conj v := by ring
      _ = _ := by rw [← hV']; linear_combination ((b i : ℂ) * conj (z.val i) * x.val i * v) * hv1
  have hbil := congrArg (fun t : ℂ => t * (conj X * conj v))
    (dotProduct_symm_mulVec A hA z.val x.val)
  simp only [dotProduct, Finset.sum_mul, hleft, hright] at hbil
  have hIm := congrArg Complex.im hbil
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.conj_im, mul_neg, Finset.sum_neg_distrib] at hIm
  have hcancel : ∑ i, (a i + b i) * (r i).im = 0 := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith only [hIm]
  by_contra! hc
  have hall (i : Fin (d+1)) : (r i).im < 0 := by
    refine Fin.cases ?_ (fun j => hc j) i
    simp [r, hx0, hz0, hvi]
  have hex : ∃ j, 0 < a j + b j := by
    by_contra! h
    have hn := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
    rw [Finset.sum_add_distrib, hSa, hSb] at hn
    norm_num at hn
  obtain ⟨j, hj⟩ := hex
  have hlt : (∑ i, (a i + b i) * (r i).im) < 0 := by
    have H := Finset.sum_lt_sum
      (f := fun i : Fin (d+1) => (a i + b i) * (r i).im)
      (g := fun _ => (0 : ℝ))
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (add_nonneg (ha i) (hb i)) (hall i).le)
      ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hj (hall j)⟩
    simpa using H
  linarith only [hcancel, hlt]

/-- Two contacts of a normalized polynomial admit a one-coordinate quadratic
interpolant whose boundary values have modulus at most one. -/
theorem exists_oneCoordinate_diskQuadratic_at_contacts (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hn : polydiskNorm p ≤ 1) (x z : Torus 3)
    (hx : ‖eval x.val p‖ = 1) (hz : ‖eval z.val p‖ = 1) :
    ∃ i : Fin 3, ∃ a b c : ℂ,
      (∀ t : ℂ, ‖t‖ = 1 → ‖a + b*t + c*t^2‖ ≤ 1) ∧
      a+b*x.val i+c*(x.val i)^2 = eval x.val p ∧
      a+b*z.val i+c*(z.val i)^2 = eval z.val p := by
  let X := eval x.val p
  let Z := eval z.val p
  have hX : ‖X‖ = 1 := hx
  have hZ : ‖Z‖ = 1 := hz
  by_cases e : X = Z
  · refine ⟨0, X, 0, 0, ?_, ?_, ?_⟩
    · intro t _
      simpa using hX.le
    · simp [X]
    · simpa [X,Z] using e
  have hnz : Z * conj X ≠ 1 := by
    intro h
    apply e
    calc
      X = (Z * conj X) * X := by rw [h, one_mul]
      _ = Z := by rw [mul_assoc, mul_comm (conj X), mul_conj_eq_one_of_norm_one hX, mul_one]
  obtain ⟨v, hv, hvn, hvi⟩ :=
    exists_unitRoot_im_pos (Z * conj X) (by simp [norm_mul, hZ, hX]) hnz
  obtain ⟨A, hA, hA'⟩ := exists_symmetric_homogeneousLift p hp
  let x' : Torus 4 := ⟨Fin.cases 1 x.val, fun i => Fin.cases (by simp) x.property i⟩
  let z' : Torus 4 := ⟨Fin.cases 1 z.val, fun i => Fin.cases (by simp) z.property i⟩
  have eX : eval x'.val (quadraticPolynomial A) = X := by
    change eval (Fin.cases 1 x.val) (quadraticPolynomial A)=_
    rw [← eval_pinLift, hA', pinLift_homogeneousLift]
  have eZ : eval z'.val (quadraticPolynomial A) = Z := by
    change eval (Fin.cases 1 z.val) (quadraticPolynomial A)=_
    rw [← eval_pinLift, hA', pinLift_homogeneousLift]
  have hb : polydiskNorm (quadraticPolynomial A) ≤ 1 := by
    rwa [hA', polydiskNorm_homogeneousLift p hp]
  obtain ⟨j, hj⟩ := select_phase_coordinate A hA x' z' rfl rfl v hvn hvi
    (by rw [eX, eZ, hv]) hb (by rw [eX]; exact hX) (by rw [eZ]; exact hZ)
  refine ⟨j, ?_⟩
  exact exists_diskQuadratic_of_phase_test (x.property j) (z.property j) hX
    hvn hvi hv hj

end Tridisk.ContactGeometry
