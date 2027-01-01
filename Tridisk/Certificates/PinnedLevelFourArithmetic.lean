import Tridisk.Certificates.PinnedLevelFourProblem
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-! The arithmetic soundness lemmas for the level-four certificate.
A square factor and a diagonally dominant remainder certify each positive
integer block without exact rational matrix inversion. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix


theorem realMatrix_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) :
    realMatrix (A * B) = realMatrix A * realMatrix B := by
  ext i j
  simp [realMatrix, Matrix.mul_apply]

theorem realMatrix_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

theorem realMatrix_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    realMatrix (A - B) = realMatrix A - realMatrix B := by
  ext i j
  simp [realMatrix]

theorem realMatrix_smul {m n : ℕ} (d : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    realMatrix (d • A) = (d : ℝ) • realMatrix A := by
  ext i j
  simp [realMatrix, smul_eq_mul]

theorem realPSD_unscale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : 0 < r) (h : (r • A).PosSemidef) : A.PosSemidef := by
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hr)] using
    realPSD_smul h (inv_nonneg.mpr hr.le)

theorem realPSD_of_dominant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, (∑ j, if i = j then 0 else |A i j|) ≤ A i i) : A.PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs j i]
  let w (i j : Fin n) := if i = j then (0 : ℝ) else |A i j|
  have hw (i j : Fin n) : w i j = w j i := by simp [w, eq_comm, hs]
  have hlocal (i j : Fin n) :
      (if i = j then 2 * (A i i * x i ^ 2) else 0) -
        (w i j * x i ^ 2 + w i j * x j ^ 2) ≤ 2 * (x i * A i j * x j) := by
    by_cases hij : i = j
    · subst j
      simp [w]
      ring_nf
      exact le_rfl
    · simp only [hij, if_false, w, zero_sub]
      have hl : -|x i| * |A i j| * |x j| ≤ x i * A i j * x j := by
        simpa only [abs_mul, neg_mul] using neg_abs_le (x i * A i j * x j)
      have hn := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|x i| - |x j|))
      have hxi : |x i| ^ 2 = x i ^ 2 := sq_abs _
      have hxj : |x j| ^ 2 = x j ^ 2 := sq_abs _
      rw [← hxi, ← hxj]
      nlinarith only [hl, hn]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hlocal i j
  have diag (i : Fin n) : (∑ j : Fin n,
      if i = j then 2 * (A i i * x i ^ 2) else 0) = 2 * (A i i * x i ^ 2) := by simp
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, diag, ← Finset.mul_sum] at ht
  have hswap : (∑ i, ∑ j, w i j * x j ^ 2) = (∑ i, ∑ j, w i j * x i ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw j i])
  rw [hswap] at ht
  simp only [← Finset.sum_mul] at ht
  have he : 0 ≤ ∑ i, (A i i - ∑ j, w i j) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hd i)) (sq_nonneg _)
  simp only [sub_mul, Finset.sum_sub_distrib] at he
  change 0 ≤ _ ⬝ᵥ _
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  have hassoc : (∑ i, ∑ j, x i * (A i j * x j)) = (∑ i, ∑ j, x i * A i j * x j) := by simp [mul_assoc]
  rw [hassoc]
  linarith

/-- Numerator of the residual after removing a square factor. -/
def factorRemainder {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ := (s * s) • A - m • (B * Bᵀ)

theorem integerPSD_of_factor {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (hs : 0 < s) (hm : 0 ≤ m)
    (hSym : ∀ i j, factorRemainder s m A B i j = factorRemainder s m A B j i)
    (hDom : ∀ i, (∑ j, if i = j then 0 else |factorRemainder s m A B i j|) ≤
      factorRemainder s m A B i i) : (realMatrix A).PosSemidef := by
  let R := factorRemainder s m A B
  have hR : (realMatrix R).PosSemidef := realPSD_of_dominant _ (fun i j => by
      change (R i j : ℝ) = (R j i : ℝ)
      exact congrArg (fun t : ℤ => (t : ℝ)) (hSym i j)) (fun i => by
    have hi : ((∑ j, if i = j then (0 : ℤ) else |R i j| : ℤ) : ℝ) ≤ (R i i : ℝ) := by
      exact_mod_cast hDom i
    simpa [realMatrix, Int.cast_sum, apply_ite] using hi)
  have hf : (realMatrix B * (realMatrix B)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (realMatrix B)
  have hsum := hR.add (realPSD_smul hf (show 0 ≤ (m : ℝ) by exact_mod_cast hm))
  have he : realMatrix R =
      ((s : ℝ) * (s : ℝ)) • realMatrix A - (m : ℝ) • (realMatrix B * (realMatrix B)ᵀ) := by
    change realMatrix ((s * s) • A - m • (B * Bᵀ)) = _
    rw [realMatrix_sub, realMatrix_smul, realMatrix_smul, realMatrix_mul,
      realMatrix_transpose, Int.cast_mul]
  rw [he, sub_add_cancel] at hsum
  exact realPSD_unscale (mul_pos (by exact_mod_cast hs) (by exact_mod_cast hs)) hsum


def principalResidual : Matrix (Fin 27) (Fin 27) ℤ := residual.submatrix principal principal

theorem factorRemainder_symmetric {n : ℕ} (s m : ℤ)
    (A B : Matrix (Fin n) (Fin n) ℤ) (hs : ∀ i j : Fin n, A i j = A j i) :
    ∀ i j, factorRemainder s m A B i j = factorRemainder s m A B j i := by
  intro i j
  unfold factorRemainder
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have he : (∑ k, B i k * B j k) = ∑ k, B j k * B i k :=
    Finset.sum_congr rfl (fun k _ => mul_comm (B i k) (B j k))
  rw [hs i j, he]

theorem thirdDefect_symmetric (k : Fin 3) (i j : Fin 10) :
    thirdDefect k i j = thirdDefect k j i := by
  simp only [thirdDefect]
  rw [show levelThreeGram ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      levelThreeGram ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ from symmetricTable_symm _ _ _,
      show levelThreeGram (thirdShift k i) (thirdShift k j) =
      levelThreeGram (thirdShift k j) (thirdShift k i) from symmetricTable_symm _ _ _]

theorem list_finRange_sum {n : ℕ} (f : Fin n → ℤ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, Fin.sum_univ_succ]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply]
    rw [ih]
    rfl

def fastRemainder {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : ℤ :=
  (s * s) * A i j - m * (((List.finRange n).map fun k => B i k * B j k).sum)

theorem fastRemainder_eq {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : fastRemainder s m A B i j = factorRemainder s m A B i j := by
  unfold fastRemainder factorRemainder
  rw [list_finRange_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, zsmul_eq_mul, Int.cast_id]

def fastDominantRow {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) : Bool :=
  decide (((List.finRange n).map fun j => if i = j then 0 else |fastRemainder s m A B i j|).sum ≤
    fastRemainder s m A B i i)

def fastDominant {n : ℕ} (s m : ℤ) (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all (fastDominantRow s m A B)

theorem factorDominant_of_fastDominant {n : ℕ} {s m : ℤ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (h : fastDominant s m A B = true) :
    ∀ i, (∑ j, if i = j then 0 else |factorRemainder s m A B i j|) ≤
      factorRemainder s m A B i i := by
  intro i
  have he := (List.all_eq_true.mp h) i (List.mem_finRange i)
  simpa only [fastDominantRow, decide_eq_true_eq, fastRemainder_eq, list_finRange_sum] using he

theorem cases8 (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem cases10 (P : Fin 10 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem cases20 (P : Fin 20 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9)
    (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem cases27 (P : Fin 27 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9)
    (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24)
    (h25 : P 25) (h26 : P 26) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

theorem cases35 (P : Fin 35 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9)
    (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14)
    (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19)
    (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24)
    (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29)
    (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption


end Tridisk.Certificates.PinnedLevelFour
