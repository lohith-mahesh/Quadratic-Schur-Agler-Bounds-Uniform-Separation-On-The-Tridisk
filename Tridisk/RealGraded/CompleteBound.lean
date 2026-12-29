import Tridisk.RealGraded.PlanarCompleteBound
import Tridisk.RealGraded.PlanarReduction
import Tridisk.RealGraded.ConvexCompression
import Tridisk.RealGraded.JointGramCompression

/-! Complete estimates for all real unit columns, by planar Gram reduction. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix

noncomputable section
variable {n a : Type} [Fintype n] [Fintype a]
  [DecidableEq n] [DecidableEq a]

theorem complete_bound_unit (p : a → a → Polynomial 3) (u : Fin 3 → n → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ r) :
    ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤ gamma * r := by
  obtain ⟨d, hd, P, Q, t, ht₀, ht₁, hP, hQ, hPd, hQd, hgram⟩ := real_gram_two_planar u hu
  let w : Bool → ℝ := fun b => if b then 1-t else t
  let A : Bool → Fin 3 → Fin d → ℝ := fun b i k => if b then Q k i else P k i
  let v : Fin 3 → Fin d × Bool → ℝ := fun i k => Real.sqrt (w k.2) * A k.2 i k.1
  have hw (b : Bool) : 0 ≤ w b := by cases b <;> simp [w, ht₀, sub_nonneg.mpr ht₁]
  have hws : ∑ b, w b = 1 := by simp [w, Fintype.sum_bool]
  have hcv : ∀ b, ‖gradedEval p (fun i k => (A b i k : ℂ)) (fun i k => (A b i k : ℂ))‖ ≤ gamma*r := by
    have hcard : Fintype.card (Fin d) ≤ 2 := by simpa using hd
    intro b
    cases b
    · exact complete_bound_planar p hcard P hP hPd hr hp
    · exact complete_bound_planar p hcard Q hQ hQd hr hp
  have hB : 0 ≤ gamma * r := mul_nonneg gamma_pos.le hr
  have hV : ‖gradedEval p (fun i k => (v i k : ℂ)) (fun i k => (v i k : ℂ))‖ ≤ gamma * r := by
    simpa only [weightedColumns, v, Complex.ofReal_mul] using
      gradedNorm_weightedColumns p w hw hws (fun b i k => (A b i k : ℂ))
        (fun b i k => (A b i k : ℂ)) hB hcv
  have hg (i j : Fin 3) : (∑ k, u i k * u j k) = ∑ k, v i k * v j k := by
    rw [hgram]
    have hterm (k : Fin d) (b : Bool) :
        v i (k,b) * v j (k,b) = w b * (A b i k * A b j k) := by
      calc
        _ = Real.sqrt (w b)^2 * (A b i k * A b j k) := by dsimp [v]; ring
        _ = _ := by rw [Real.sq_sqrt (hw b)]
    simp only [Fintype.sum_prod_type, hterm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Fintype.sum_bool, Matrix.mul_apply, Matrix.transpose_apply, w, A,
      Bool.false_eq_true, if_false, if_true]
    ac_rfl
  have hzero : (0 : Fin 3 → ℂ) ∈ ClosedPolydisk 3 := by
    intro i
    simp
  have hγ : 1 ≤ gamma := by linarith only [gamma_bounds.1]
  have hc (i j : Fin 3) : (∑ k, (u i k : ℂ) * (u j k : ℂ)) =
      ∑ k, (v i k : ℂ) * (v j k : ℂ) := by exact_mod_cast hg i j
  exact gradedNorm_le_of_threeGrams p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))
    (fun i k => (v i k : ℂ)) (fun i k => (v i k : ℂ))
    (fun i j => by simpa only [Complex.conj_ofReal] using hc i j)
    (fun i j => by simpa only [Complex.conj_ofReal] using hc i j) hc hB hV
    ((hp 0 hzero).trans (by simpa using mul_le_mul_of_nonneg_right hγ hr))

end
end Tridisk.RealGraded
