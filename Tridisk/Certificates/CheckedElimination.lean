import Tridisk.Certificates.PinnedDualSchur

/-! Exact rational matrix positivity from fraction-free symmetric
elimination. Matrices in the checker have their dimension in the type. -/

namespace Tridisk.Certificates.PinnedDual

abbrev IntegerMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

private def crossNumerator {n : ℕ} (A : IntegerMatrix (n+1)) (i j : Fin n) : ℤ :=
  A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

private def nextBlock {n : ℕ} (d : ℤ) (A : IntegerMatrix (n+1)) : IntegerMatrix n :=
  fun i j => crossNumerator A i j / d

def pivotCheck : (n : ℕ) → ℤ → IntegerMatrix n → Bool
  | 0, _, _ => true
  | n+1, d, A =>
    decide (0 < A 0 0) &&
      decide (∀ i j : Fin n, crossNumerator A i j % d = 0) &&
      pivotCheck n (A 0 0) (nextBlock d A)

def realEntries {n : ℕ} (A : IntegerMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j

theorem pivotCheck_nonnegative {n : ℕ} {d : ℤ} {A : IntegerMatrix n} (hd : 0 < d)
    (hs : ∀ i j, A i j = A j i) (h : pivotCheck n d A = true) :
    ∀ x, 0 ≤ qform (realEntries A) x := by
  induction n generalizing d with
  | zero => intro x; simp [qform]
  | succ n ih =>
    simp only [pivotCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hp, hdvd⟩, hcheck⟩
    have hSym (i j : Fin n) : nextBlock d A i j = nextBlock d A j i := by
      unfold nextBlock crossNumerator
      rw [hs i.succ j.succ, hs i.succ 0, hs j.succ 0, mul_comm (A 0 i.succ)]
    have hstep (i j : Fin n) :
        (d : ℝ) * realEntries (nextBlock d A) i j =
          realEntries A 0 0 * realEntries A i.succ j.succ -
            realEntries A i.succ 0 * realEntries A 0 j.succ := by
      have hz := Int.emod_add_ediv (crossNumerator A i j) d
      rw [hdvd i j, zero_add] at hz
      change (d : ℝ) * ((crossNumerator A i j / d : ℤ) : ℝ) = _
      unfold crossNumerator at hz
      unfold realEntries
      exact_mod_cast hz
    exact positive_fractionFree_step (realEntries A) (realEntries (nextBlock d A))
      (by exact_mod_cast hd)
      (by unfold realEntries; exact_mod_cast hp)
      (fun i => by unfold realEntries; exact_mod_cast hs i.succ 0)
      hstep (ih hp hSym hcheck)

end Tridisk.Certificates.PinnedDual
