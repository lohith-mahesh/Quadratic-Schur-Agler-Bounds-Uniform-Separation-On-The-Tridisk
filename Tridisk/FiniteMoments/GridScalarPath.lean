import Tridisk.FiniteMoments.GridScalarAngular
import Tridisk.Foundations.TorusMaximum

/-! # Cosine control along a torus path for quadratic polynomials -/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators

private theorem angleExp_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    angleExp (∑ i ∈ s, d i) = ∏ i ∈ s, angleExp (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [angleExp]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, angleExp_add, ih]

private def integerFrequency (a : Fin 3 →₀ ℕ) (v : Fin 3 → ℤ) : ℤ :=
  ∑ i, (a i : ℤ) * v i

private theorem integerFrequency_le (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ p.support) (v : Fin 3 → ℤ) (D : ℕ)
    (hD : ∀ i, |v i| ≤ (D : ℤ)) : |integerFrequency m v| ≤ ((2*D : ℕ) : ℤ) := by
  have hd' := (MvPolynomial.le_totalDegree hm).trans hp
  rw [Finsupp.sum_fintype _ _ (by simp)] at hd'
  have hd : (∑ i, (m i : ℤ)) ≤ 2 := by exact_mod_cast hd'
  unfold integerFrequency
  calc
    |∑ i, (m i : ℤ) * v i| ≤ ∑ i, |(m i : ℤ)*v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (m i : ℤ) * (D : ℤ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hD i) (Int.natCast_nonneg _)
    _ ≤ ((2*D : ℕ) : ℤ) := by
      rw [← Finset.sum_mul, Nat.cast_mul]
      simpa using mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg D)

private theorem phase_eval (p : Polynomial 3) (z : Fin 3 → ℂ) (v : Fin 3 → ℤ) (t : ℝ) :
    MvPolynomial.eval (fun i => z i * angleExp ((v i : ℝ)*t)) p =
      ∑ a ∈ p.support, (MvPolynomial.coeff a p * ∏ i, z i ^ a i) *
        angleExp t ^ integerFrequency a v := by
  classical
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [← angleExp_int_mul]
  simp_rw [← angleExp_nat_mul]
  rw [← angleExp_sum]
  congr 1
  simp [integerFrequency, Finset.sum_mul, mul_assoc]

theorem angular_path_lower_integer (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (z : Torus 3) (h0 : MvPolynomial.eval z.val p = 1)
    (hunit : ∀ w : Torus 3, ‖MvPolynomial.eval w.val p‖ ≤ 1)
    (v : Fin 3 → ℤ) (D : ℕ) (hD : ∀ i, |v i| ≤ (D : ℤ))
    (t : ℝ) (ht : 0 ≤ t) (hfreq : (2*(D : ℝ)) * t ≤ Real.pi) :
    Real.cos (2*(D : ℝ)*t) ≤ (MvPolynomial.eval
      (fun i => z.val i * angleExp ((v i : ℝ)*t)) p).re := by
  by_cases hDz : D = 0
  · subst D
    have hv (i : Fin 3) : v i = 0 := by have := abs_nonpos_iff.mp (hD i); exact this
    simp [hv, angleExp, h0]
  let f (t : ℝ) := (MvPolynomial.eval (fun i => z.val i * angleExp ((v i : ℝ)*t)) p).re
  have hf : Continuous f := by
    dsimp [f, angleExp]
    apply Complex.continuous_re.comp ((continuous_scalar_eval p).comp ?_)
    fun_prop
  have hunit' (t : ℝ) : |f t| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans (hunit ⟨_, fun i => ?_⟩)
    simp [norm_mul, angleExp_norm, z.property i]
  have hf0 : f 0 = 1 := by simp [f, angleExp, h0]
  let J := {a // a ∈ p.support}
  let k (a : J) := integerFrequency a.val v
  let c (a : J) := MvPolynomial.coeff a.val p * ∏ i, z.val i ^ a.val i
  have hdeg (a : J) : |k a| ≤ ((2*D : ℕ) : ℤ) :=
    integerFrequency_le p hp a.val a.property v D hD
  have hn : HasLaurentNumerator (2*D) f := by
    convert frequencySum_hasLaurentNumerator (2*D) k c hdeg using 1
    funext t
    dsimp only [f]
    rw [phase_eval, ← Finset.sum_attach, ← Finset.univ_eq_attach]
  have hnR : (0 : ℝ) < (2*D : ℕ) := by exact_mod_cast (show 0 < 2*D by omega)
  have ht' : t ≤ Real.pi/((2*D : ℕ) : ℝ) := (le_div_iff₀ hnR).2
    (by simpa [mul_comm] using hfreq)
  simpa [f] using cosine_lower_of_LaurentNumerator (2*D) (by omega) f hn hf hunit' hf0 t ht ht'

private theorem common_denominator (q : Fin 3 → ℚ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ v : Fin 3 → ℤ, ∀ i, (v i : ℝ)/(Q : ℝ) = (q i : ℝ) := by
  let Q : ℕ := ∏ i, (q i).den
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (q i).den_pos
  let v (i : Fin 3) : ℤ := (q i).num * (∏ j ∈ Finset.univ.erase i, (q j).den : ℕ)
  refine ⟨Q, hQ, v, fun i => ?_⟩
  let a : ℕ := ∏ j ∈ Finset.univ.erase i, (q j).den
  have ha : 0 < a := Finset.prod_pos fun j _ => (q j).den_pos
  have hQ' : Q = a * (q i).den :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  change ((((q i).num * (a : ℕ) : ℤ) : ℝ)/(Q : ℝ)) = _
  rw [hQ', Rat.cast_def]
  push_cast
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
  field_simp [ha', hd'] <;> ring

private theorem angular_path_lower_rat (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (z : Torus 3) (h0 : MvPolynomial.eval z.val p = 1)
    (hunit : ∀ w : Torus 3, ‖MvPolynomial.eval w.val p‖ ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (hL' : 2*L ≤ Real.pi)
    (q : Fin 3 → ℚ) (hq : ∀ i, |(q i : ℝ)| ≤ L) :
    Real.cos (2*L) ≤ (MvPolynomial.eval (fun i => z.val i * angleExp (q i : ℝ)) p).re := by
  obtain ⟨Q, hQ, v, hv⟩ := common_denominator q
  let D : ℕ := Finset.univ.sup (fun i => (v i).natAbs)
  have hD (i : Fin 3) : |v i| ≤ (D : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hD' : (D : ℝ) ≤ L*(Q : ℝ) := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (v i).natAbs)
    change ((Finset.univ.sup (fun i => (v i).natAbs) : ℕ) : ℝ) ≤ _
    rw [he]
    have hi' := hq i
    rw [← hv i, abs_div, abs_of_nonneg hQR.le] at hi'
    rw [Int.cast_natAbs, Int.cast_abs]
    exact (div_le_iff₀ hQR).mp hi'
  have hB : (2*(D : ℝ))*(1/(Q : ℝ)) ≤ 2*L := by
    rw [mul_one_div, div_le_iff₀ hQR]
    nlinarith
  have hb := angular_path_lower_integer p hp z h0 hunit v D hD (1/(Q : ℝ))
    (by positivity) (hB.trans hL')
  refine le_trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hL' hB) ?_
  simpa only [mul_one_div, hv] using hb

/-- At a normalized torus maximum a quadratic cannot fall below the cosine
envelope for uniformly small angular displacements. -/
theorem angular_path_lower (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (z : Torus 3) (h0 : MvPolynomial.eval z.val p = 1)
    (hunit : ∀ w : Torus 3, ‖MvPolynomial.eval w.val p‖ ≤ 1)
    (L : ℝ) (hL : 0 < L) (hL' : 2*L ≤ Real.pi)
    (u : Fin 3 → ℝ) (hu : ∀ i, |u i| ≤ L) :
    Real.cos (2*L) ≤ (MvPolynomial.eval (fun i => z.val i * angleExp (u i)) p).re := by
  let f (u : Fin 3 → ℝ) := (MvPolynomial.eval (fun i => z.val i * angleExp (u i)) p).re
  have hf : Continuous f := by
    dsimp [f, angleExp]
    apply Complex.continuous_re.comp ((continuous_scalar_eval p).comp ?_)
    fun_prop
  let good : Set (Fin 3 → ℝ) := {u | Real.cos (2*L) ≤ f u}
  have hc : IsClosed good := isClosed_le continuous_const hf
  change u ∈ good
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ha (i : Fin 3) :
      ∃ q : ℚ, max (-L) (u i - ε) < (q : ℝ) ∧
        (q : ℝ) < min L (u i + ε) := by
    have hp := abs_le.mp (hu i)
    apply exists_rat_btwn
    apply max_lt <;> apply lt_min <;> linarith
  choose q hq₀ hq₁ using ha
  refine ⟨fun i => (q i : ℝ), ?_, ?_⟩
  · exact angular_path_lower_rat p hp z h0 hunit L hL.le hL' q
      (fun i => abs_le.mpr ⟨(lt_of_le_of_lt (le_max_left _ _) (hq₀ i)).le,
        (lt_of_lt_of_le (hq₁ i) (min_le_left _ _)).le⟩)
  · rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    change ‖u i - (q i : ℝ)‖ < ε
    rw [Real.norm_eq_abs, abs_lt]
    have h1 := lt_of_le_of_lt (le_max_right _ _) (hq₀ i)
    have h2 := lt_of_lt_of_le (hq₁ i) (min_le_right _ _)
    constructor <;> linarith

end Tridisk.FiniteMoments.Grid
