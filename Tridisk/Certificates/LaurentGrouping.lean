import Tridisk.Certificates.LaurentSquares
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Checking explicit frequency groups avoids repeated sparse-map merging:
ordinary finite permutations certify that every product contributes exactly once. -/

namespace Tridisk.Certificates.LaurentSquares

open scoped BigOperators

abbrev Pair (n : ℕ) := Fin n × Fin n

def pairs (n : ℕ) : List (Pair n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)

def pairKey {n : ℕ} (p : Pair n) : ℕ := p.1.val * n + p.2.val

def sortPairs {n : ℕ} (l : List (Pair n)) : List (Pair n) :=
  l.mergeSort (fun a b => decide (pairKey a ≤ pairKey b))

theorem perm_of_sort_eq {n : ℕ} {l r : List (Pair n)} (h : sortPairs l = sortPairs r) :
    l.Perm r := by
  have hl : (sortPairs l).Perm l := List.mergeSort_perm _ _
  have hr : (sortPairs r).Perm r := List.mergeSort_perm _ _
  apply hl.symm.trans
  rwa [h]

theorem listSum_finRange {A : Type*} [AddCommMonoid A] {n : ℕ} (f : Fin n → A) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.finRange_succ_eq_map, Fin.sum_univ_succ, ih]

theorem listSum_flatMap {A B C : Type*} [AddCommMonoid C]
    (l : List A) (k : A → List B) (f : B → C) :
    ((l.flatMap k).map f).sum = (l.map fun a => ((k a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_append]

theorem listSum_pairs {n : ℕ} {A : Type*} [AddCommMonoid A] (f : Pair n → A) :
    ((pairs n).map f).sum = ∑ i, ∑ j, f (i, j) := by
  simp only [pairs, listSum_flatMap, List.map_map, Function.comp_apply, listSum_finRange]

structure Row (n m : ℕ) where
  frequency : Frequency
  constant : ℤ
  leftPairs : List (Pair n)
  rightPairs : List (Pair m)

def gramEntry {m k : ℕ} (f : Fin k → Fin m → ℤ) (p : Pair m) : ℤ :=
  ∑ j, f j p.1 * f j p.2

def pinProduct {n : ℕ} (c : Fin n → ℤ) (p : Pair n) : ℤ :=
  c p.1 * c p.2

def Row.error {n m k : ℕ} (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ) (g : Row n m) : ℤ :=
  g.constant - (g.leftPairs.map (pinProduct c)).sum - (g.rightPairs.map (gramEntry f)).sum

noncomputable def groupedSpectrum {n m k : ℕ} (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ)
    (rows : List (Row n m)) : Spectrum :=
  (rows.map fun g => Finsupp.single g.frequency (g.error c f)).sum

def rowsAbsSum {n m k : ℕ} (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ)
    (rows : List (Row n m)) : ℤ :=
  (rows.map fun g => |g.error c f|).sum

private theorem groupedPairs_eq {n : ℕ} {G : Type*}
    (rows : List G) (ν : G → Frequency) (entries : G → List (Pair n))
    (a : Fin n → Exponent) (w : Pair n → ℤ)
    (hperm : (rows.flatMap entries).Perm (pairs n))
    (hrow : ∀ g ∈ rows, ∀ p ∈ entries g, difference (a p.1) (a p.2) = ν g) :
    (rows.map fun g => Finsupp.single (ν g) (((entries g).map w).sum)).sum =
      ∑ i, ∑ j, Finsupp.single (difference (a i) (a j)) (w (i, j)) := by
  let s (p : Pair n) := Finsupp.single (difference (a p.1) (a p.2)) (w p)
  have hr (g : G) (hg : g ∈ rows) :
      Finsupp.single (ν g) (((entries g).map w).sum) = (((entries g).map s).sum) := by
    change Finsupp.singleAddHom (ν g) (((entries g).map w).sum) = _
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply, Finsupp.singleAddHom_apply, s, hrow g hg p hp]
  rw [List.map_congr_left hr, ← listSum_flatMap]
  exact ((hperm.map s).sum_eq).trans (listSum_pairs s)

private theorem sum_squareSpectrum_eq_gramEntry {m k : ℕ} (a : Fin m → Exponent)
    (f : Fin k → Fin m → ℤ) :
    (∑ j, squareSpectrum a (f j)) =
      ∑ i, ∑ j, Finsupp.single (difference (a i) (a j)) (gramEntry f (i, j)) := by
  unfold squareSpectrum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ k, (Finsupp.singleAddHom (difference (a i) (a j))) (f k i * f k j)) =
    (Finsupp.singleAddHom (difference (a i) (a j))) (∑ k, f k i * f k j)
  exact (map_sum _ _ _).symm

theorem squareResidual_eq_groupedSpectrum {n m k : ℕ}
    (a : Fin n → Exponent) (c : Fin n → ℤ) (b : Fin m → Exponent)
    (f : Fin k → Fin m → ℤ) (base : ℤ) (rows : List (Row n m))
    (hbase : (rows.map Row.constant).sum = base ^ 2)
    (hconst : ∀ r ∈ rows, r.constant ≠ 0 → r.frequency = (0, 0, 0))
    (hp : (rows.flatMap Row.leftPairs).Perm (pairs n))
    (hg : (rows.flatMap Row.rightPairs).Perm (pairs m))
    (hpFreq : ∀ r ∈ rows, ∀ p ∈ r.leftPairs, difference (a p.1) (a p.2) = r.frequency)
    (hgFreq : ∀ r ∈ rows, ∀ p ∈ r.rightPairs, difference (b p.1) (b p.2) = r.frequency) :
    squareResidual a c b f base = groupedSpectrum c f rows := by
  have h1 := groupedPairs_eq rows Row.frequency Row.leftPairs a (pinProduct c) hp hpFreq
  have h2 := groupedPairs_eq rows Row.frequency Row.rightPairs b (gramEntry f) hg hgFreq
  have hm : (rows.map fun r => Finsupp.single r.frequency r.constant).sum =
      Finsupp.single (0, 0, 0) (base ^ 2) := by
    rw [← hbase]
    change ((rows.map fun r => Finsupp.single r.frequency r.constant).sum) =
      Finsupp.singleAddHom (0, 0, 0) ((rows.map Row.constant).sum)
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    by_cases h : r.constant = 0
    · simp [h, Function.comp_apply, Finsupp.single_zero]
    · simp [hconst r hr h, Function.comp_apply]
  have hx (l : List (Row n m)) :
    groupedSpectrum c f l =
      (l.map fun r => Finsupp.single r.frequency r.constant).sum -
      (l.map fun r => Finsupp.single r.frequency ((r.leftPairs.map (pinProduct c)).sum)).sum -
      (l.map fun r => Finsupp.single r.frequency ((r.rightPairs.map (gramEntry f)).sum)).sum := by
    induction l with
    | nil => simp [groupedSpectrum]
    | cons r l ih =>
      have hsplit : Finsupp.single r.frequency (r.error c f) =
          Finsupp.single r.frequency r.constant -
            Finsupp.single r.frequency ((r.leftPairs.map (pinProduct c)).sum) -
            Finsupp.single r.frequency ((r.rightPairs.map (gramEntry f)).sum) := by
        simp [Row.error, Finsupp.single_sub]
      simp only [groupedSpectrum, List.map_cons, List.sum_cons] at ih ⊢
      rw [hsplit, ih]
      abel
  rw [hx, hm, h1, h2, ← sum_squareSpectrum_eq_gramEntry]
  rfl

theorem eval_groupedSpectrum_bound {n m k : ℕ} {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (c : Fin n → ℤ) (f : Fin k → Fin m → ℤ) (rows : List (Row n m)) :
    ‖evaluation x y z (groupedSpectrum c f rows)‖ ≤ (rowsAbsSum c f rows : ℝ) := by
  induction rows with
  | nil => simp [groupedSpectrum, rowsAbsSum]
  | cons r rows ih =>
    simp only [groupedSpectrum, rowsAbsSum, List.map_cons, List.sum_cons, map_add,
      Int.cast_add, evaluation_single] at ih ⊢
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [Complex.norm_mul, character_norm hx hy hz, mul_one, Complex.norm_intCast, Int.cast_abs]

end Tridisk.Certificates.LaurentSquares
