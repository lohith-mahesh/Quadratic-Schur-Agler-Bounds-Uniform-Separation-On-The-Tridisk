import Tridisk.RealGraded.ComparableDilation
import Tridisk.RealGraded.ComparableConvex
import Tridisk.RealGraded.ConvexCompression
import Tridisk.RealGraded.GradeSign
import Tridisk.RealGraded.JointGramCompression
import Tridisk.RealGraded.RankOnePair
import Tridisk.RealGraded.ScalarMatrixMaximum
import Tridisk.Foundations.Constants

/-! The complete comparison for comparable real incoming and outgoing
Grams reduces to the symmetric case and a two-sign compression. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

noncomputable section
variable {a n : Type} [Fintype a] [Fintype n] [DecidableEq a] [DecidableEq n]

private theorem psd_realColumnGram {m : Type*} [Fintype m] (x : Fin 3 → m → ℝ) :
    (realColumnGram x).PosSemidef := by
  let F : Matrix (Fin 3) m ℝ := x
  have h : realColumnGram x = F * Fᴴ := by
    ext i j
    simp [realColumnGram, F, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem gram_fixed_factor {P : RealGram 3} (hP : P.PosSemidef) :
    ∃ x : Fin 3 → Fin 3 → ℝ, realColumnGram x = P := by
  let F := hP.sqrt
  refine ⟨F, ?_⟩
  have h : realColumnGram F = F * Fᴴ := by
    ext i j
    simp [realColumnGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h, show Fᴴ = F from hP.posSemidef_sqrt.isHermitian, hP.sqrt_mul_self]

private def fixedColumns (x y : Fin 3 → Fin 3 → ℝ) (neg : Bool) :
    Fin 3 → (Fin 3 ⊕ Fin 3) → ℝ :=
  fun i => Sum.elim (x i) (fun j => if neg then - y i j else y i j)

private def mixedRealGram {m : Type*} [Fintype m] (u v : Fin 3 → m → ℝ) : RealGram 3 :=
  fun i j => ∑ k, v i k * u j k

private theorem fixedGrams (x y : Fin 3 → Fin 3 → ℝ) :
    let U := fixedColumns x y false
    let V := fixedColumns x y true
    realColumnGram U = realColumnGram x + realColumnGram y ∧
      realColumnGram V = realColumnGram x + realColumnGram y ∧
      mixedRealGram U V = realColumnGram x - realColumnGram y := by
  dsimp only
  constructor
  · ext i j; simp [realColumnGram, fixedColumns, Fintype.sum_sum_type]
  constructor
  · ext i j; simp [realColumnGram, fixedColumns, Fintype.sum_sum_type]
  · ext i j; simp [realColumnGram, mixedRealGram, fixedColumns, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem thinPair_realization
    (p : a → a → Polynomial 3) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r)
    (hsymm : ∀ (m : Type) [Fintype m] [DecidableEq m] (u : Fin 3 → m → ℝ),
      (∀ i, realColumnGram u i i ≤ 1) →
      ‖gradedEval p (complexColumns u) (complexColumns u)‖ ≤ gamma * r)
    (K : RealGram 3 × RealGram 3) (hK : ThinGramPair K) :
    ∃ U V : Fin 3 → (Fin 3 ⊕ Fin 3) → ℝ,
      realColumnGram U = K.1 + K.2 ∧ realColumnGram V = K.1 + K.2 ∧
      mixedRealGram U V = K.1 - K.2 ∧
      ‖gradedEval p (complexColumns U) (complexColumns V)‖ ≤ gamma * r := by
  have hrg : r ≤ gamma * r := le_mul_of_one_le_left hr (by linarith only [gamma_bounds.1])
  have hB : 0 ≤ gamma * r := mul_nonneg gamma_pos.le hr
  have h₀ := (hp 0 (by intro i; simp)).trans hrg
  rcases hK with ⟨hK, hZ | hZ⟩ | ⟨x, y, hxy, rfl⟩
  · obtain ⟨y, hy⟩ := gram_fixed_factor hK.2.1
    let U := fixedColumns (0 : Fin 3 → Fin 3 → ℝ) y false
    let V := fixedColumns (0 : Fin 3 → Fin 3 → ℝ) y true
    obtain ⟨hU, hV, hm⟩ := fixedGrams 0 y
    have hp0 : realColumnGram (0 : Fin 3 → Fin 3 → ℝ) = K.1 := by
      ext i j
      simp [realColumnGram, hZ]
    rw [hp0, hy] at hU hV hm
    refine ⟨U, V, hU, hV, hm, ?_⟩
    have hVneg : complexColumns V = fun i j => - complexColumns U i j := by
      funext i j
      rcases j with j | j <;> simp [U, V, complexColumns, fixedColumns]
    rw [hVneg]
    exact (gradedNorm_outgoing_neg_le p _ _).trans (@hsymm _ _ _ U (fun i => by
      rw [hU]
      exact hK.2.2 i))
  · obtain ⟨x, hx⟩ := gram_fixed_factor hK.1
    let U := fixedColumns x (0 : Fin 3 → Fin 3 → ℝ) false
    let V := fixedColumns x (0 : Fin 3 → Fin 3 → ℝ) true
    obtain ⟨hU, hV, hm⟩ := fixedGrams x 0
    have hq0 : realColumnGram (0 : Fin 3 → Fin 3 → ℝ) = K.2 := by
      ext i j
      simp [realColumnGram, hZ]
    rw [hx, hq0] at hU hV hm
    refine ⟨U, V, hU, hV, hm, ?_⟩
    have hVU : V = U := by
      funext i j
      rcases j with j | j <;> simp [U, V, fixedColumns]
    rw [hVU]
    exact @hsymm _ _ _ U (fun i => by rw [hU]; exact hK.2.2 i)
  · let X : Fin 3 → Fin 3 → ℝ := fun i j => if j = 0 then x i else 0
    let Y : Fin 3 → Fin 3 → ℝ := fun i j => if j = 0 then y i else 0
    have hX : realColumnGram X = vectorGram x := by
      ext i j
      simp [realColumnGram, vectorGram, X, ite_mul, mul_ite]
    have hY : realColumnGram Y = vectorGram y := by
      ext i j
      simp [realColumnGram, vectorGram, Y, ite_mul, mul_ite]
    let U := fixedColumns X Y false
    let V := fixedColumns X Y true
    obtain ⟨hU, hV, hm⟩ := fixedGrams X Y
    rw [hX, hY] at hU hV hm
    refine ⟨U, V, hU, hV, hm, ?_⟩
    have hb := (gradedNorm_rankOnePair p x y hxy hr hp).trans hrg
    apply gradedNorm_le_of_threeGrams p _ _ (signColumns x y false) (signColumns x y true)
      _ _ _ hB hb h₀
    · intro i j
      simpa [complexColumns, ← Complex.ofReal_mul, ← Complex.ofReal_sum, signColumns,
          Fintype.sum_bool, vectorGram, realColumnGram, add_comm] using
        congrArg (fun P : RealGram 3 => ((P i j : ℝ) : ℂ)) hU
    · intro i j
      simpa [complexColumns, ← Complex.ofReal_mul, ← Complex.ofReal_sum, signColumns,
          Fintype.sum_bool, vectorGram, realColumnGram, add_comm] using
        congrArg (fun P : RealGram 3 => ((P i j : ℝ) : ℂ)) hV
    · intro i j
      simpa [complexColumns, ← Complex.ofReal_mul, ← Complex.ofReal_sum, signColumns,
          Fintype.sum_bool, vectorGram, mixedRealGram, sub_eq_add_neg, add_comm] using
        congrArg (fun P : RealGram 3 => ((P i j : ℝ) : ℂ)) hm

omit [DecidableEq n] in
private theorem balancedGram_division (u v : Fin 3 → n → ℝ)
    (hG : realColumnGram u = realColumnGram v)
    (hM : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) :
    let P := realColumnGram (fun i k => (u i k + v i k) / 2)
    let Q := realColumnGram (fun i k => (u i k - v i k) / 2)
    P + Q = realColumnGram u ∧ P + Q = realColumnGram v ∧ P - Q = mixedRealGram u v := by
  intro P Q
  have hPQ : P + Q = realColumnGram u := by
    ext i j
    have he := congrArg (fun A : RealGram 3 => A i j) hG
    change (∑ k, u i k * u j k) = ∑ k, v i k * v j k at he
    change (∑ k, ((u i k + v i k) / 2) * ((u j k + v j k) / 2)) +
      (∑ k, ((u i k - v i k) / 2) * ((u j k - v j k) / 2)) = _
    rw [← Finset.sum_add_distrib]
    trans ((∑ k, u i k * u j k) + ∑ k, v i k * v j k) / 2
    · rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    · change ((∑ k, u i k * u j k) + ∑ k, v i k * v j k) / 2 =
          ∑ k, u i k * u j k
      linarith only [he]
  refine ⟨hPQ, hPQ.trans hG, ?_⟩
  ext i j
  change (∑ k, ((u i k + v i k) / 2) * ((u j k + v j k) / 2)) -
    (∑ k, ((u i k - v i k) / 2) * ((u j k - v j k) / 2)) = _
  rw [← Finset.sum_sub_distrib]
  trans ((∑ k, v j k * u i k) + ∑ k, v i k * u j k) / 2
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [← hM i j]
    change (_ + _) / 2 = ∑ k, v i k * u j k
    ring

private theorem weightedGram_formula {m s : Type} [Fintype m] [Fintype s]
    (w : s → ℝ) (hw : ∀ t, 0 ≤ w t)
    (U V : s → Fin 3 → m → ℝ) (i j : Fin 3) :
    let F := weightedColumns w (fun t => complexColumns (U t))
    let G := weightedColumns w (fun t => complexColumns (V t))
    (∑ k, F i k * G j k) =
      ∑ t, (w t : ℂ) * ∑ k, ((U t i k : ℝ) : ℂ) * ((V t j k : ℝ) : ℂ) := by
  simp only [weightedColumns, complexColumns, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
  have he : (Real.sqrt (w t) : ℂ) * (Real.sqrt (w t) : ℂ) = (w t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hw t)
  linear_combination ((U t i k : ℂ) * (V t j k : ℂ)) * he

private theorem balancedGrams_bound
    (p : a → a → Polynomial 3) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r)
    (hsymm : ∀ (m : Type) [Fintype m] [DecidableEq m] (U : Fin 3 → m → ℝ),
      (∀ i, realColumnGram U i i ≤ 1) →
      ‖gradedEval p (complexColumns U) (complexColumns U)‖ ≤ gamma * r)
    (u v : Fin 3 → n → ℝ) (hG : realColumnGram u = realColumnGram v)
    (hu : ∀ i, realColumnGram u i i ≤ 1)
    (hM : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k) :
    ‖gradedEval p (complexColumns u) (complexColumns v)‖ ≤ gamma * r := by
  classical
  have hrg : r ≤ gamma * r := le_mul_of_one_le_left hr (by linarith only [gamma_bounds.1])
  have hB : 0 ≤ gamma * r := mul_nonneg gamma_pos.le hr
  have h₀ := (hp 0 (by intro i; simp)).trans hrg
  let P := realColumnGram (fun i k => (u i k + v i k) / 2)
  let Q := realColumnGram (fun i k => (u i k - v i k) / 2)
  obtain ⟨hpq₁, hpq₂, hpqm⟩ := balancedGram_division u v hG hM
  change P + Q = realColumnGram u at hpq₁
  change P + Q = realColumnGram v at hpq₂
  change P - Q = mixedRealGram u v at hpqm
  have hPQ : (P,Q) ∈ GramPairs 3 :=
    ⟨psd_realColumnGram _, psd_realColumnGram _, fun i => by
      change (P + Q) i i ≤ 1
      rw [hpq₁]
      exact hu i⟩
  obtain ⟨s, hs, w, L, hw, hws, hL, hsum⟩ := gramPairs_finiteDecomposition (P,Q) hPQ
  choose U V hU hV hm hnorm using fun t => thinPair_realization p hr hp hsymm (L t) (hL t)
  let X := weightedColumns w (fun t => complexColumns (U t))
  let Y := weightedColumns w (fun t => complexColumns (V t))
  have hXY : ‖gradedEval p X Y‖ ≤ gamma * r :=
    gradedNorm_weightedColumns p w hw hws _ _ hB hnorm
  have hP : (∑ t, w t • (L t).1) = P := by
    simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hsum
  have hQ : (∑ t, w t • (L t).2) = Q := by
    simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hsum
  have hsplus : (∑ t, w t • ((L t).1 + (L t).2)) = P + Q := by
    simp_rw [smul_add, Finset.sum_add_distrib, hP, hQ]
  have hsminus : (∑ t, w t • ((L t).1 - (L t).2)) = P - Q := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hP, hQ]
  have hstarX (i) (k : (Fin 3 ⊕ Fin 3) × s) : conj (X i k) = X i k := by
    simp [X, weightedColumns, complexColumns]
  have hstarY (i) (k : (Fin 3 ⊕ Fin 3) × s) : conj (Y i k) = Y i k := by
    simp [Y, weightedColumns, complexColumns]
  apply gradedNorm_le_of_threeGrams p _ _ X Y _ _ _ hB hXY h₀
  · intro i j
    simp only [complexColumns, Complex.conj_ofReal, hstarX]
    rw [weightedGram_formula w hw]
    have he := congrArg (fun A : RealGram 3 => (A i j : ℂ)) (hsplus.trans hpq₁)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, ← hU] at he
    simpa only [realColumnGram, mixedRealGram, Complex.ofReal_sum, Complex.ofReal_mul] using he.symm
  · intro i j
    simp only [complexColumns, Complex.conj_ofReal, hstarY]
    rw [weightedGram_formula w hw]
    have he := congrArg (fun A : RealGram 3 => (A i j : ℂ)) (hsplus.trans hpq₂)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, ← hV] at he
    simpa only [realColumnGram, mixedRealGram, Complex.ofReal_sum, Complex.ofReal_mul] using he.symm
  · intro i j
    simp only [complexColumns]
    rw [weightedGram_formula w hw]
    have he := congrArg (fun A : RealGram 3 => (A i j : ℂ)) (hsminus.trans hpqm)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, ← hm] at he
    simpa only [realColumnGram, mixedRealGram, Complex.ofReal_sum, Complex.ofReal_mul] using he.symm

/-- Comparable real linear Grams inherit the complete estimate of the
symmetric real graded model, without altering the mixed Gram. -/
theorem comparableGrams_bound_of_symmetric
    (p : a → a → Polynomial 3) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ r)
    (hsymm : ∀ (m : Type) [Fintype m] [DecidableEq m] (U : Fin 3 → m → ℝ),
      (∀ i, realColumnGram U i i ≤ 1) →
      ‖gradedEval p (complexColumns U) (complexColumns U)‖ ≤ gamma * r)
    (u v : Fin 3 → n → ℝ)
    (hu : ∀ i, realColumnGram u i i ≤ 1) (hv : ∀ i, realColumnGram v i i ≤ 1)
    (hM : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (hcomp : (realColumnGram u - realColumnGram v).PosSemidef ∨
      (realColumnGram v - realColumnGram u).PosSemidef) :
    ‖gradedEval p (complexColumns u) (complexColumns v)‖ ≤ gamma * r := by
  apply gradedNorm_of_comparable p _ u v hu hv hM hcomp
  intro m _ _ U V hG hU hC
  exact balancedGrams_bound p hr (scalarEval_le_on_closedPolydisk p hr hp) hsymm U V hG hU hC

end
end Tridisk.RealGraded
