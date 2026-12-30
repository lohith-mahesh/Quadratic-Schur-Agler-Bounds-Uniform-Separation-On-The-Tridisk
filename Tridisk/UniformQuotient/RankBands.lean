import Tridisk.UniformQuotient.OrderedTerms
import Tridisk.UniformQuotient.RaySeries

/-! Consecutive exponent bands are preserved even when a rank uses reversed
child order. -/

namespace Tridisk.Ray

def rankExponent (r : ℕ) : ℤ := 2 * (4 : ℤ) ^ r + 1

theorem rankExponent_mono : Monotone rankExponent := by
  intro a b h
  have hp : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) h
  have hq : (4 : ℤ) ^ a ≤ 4 ^ b := by exact_mod_cast hp
  unfold rankExponent
  omega

theorem rankExponent_nonneg (r : ℕ) : 0 ≤ rankExponent r := by
  unfold rankExponent
  positivity

def digitOrder {n : ℕ} (rev : Bool) (i : Fin n) : Fin n :=
  if rev then reflectedDigit i else i

theorem digitOrder_asc {n : ℕ} : StrictMono (digitOrder (n := n) false) := fun _ _ hij => hij

theorem digitOrder_desc {n : ℕ} : StrictAnti (digitOrder (n := n) true) := by
  intro i j hij
  change n - 1 - j.val < n - 1 - i.val
  have hj := j.isLt
  have hi := i.isLt
  have h : i.val < j.val := hij
  omega

private theorem band_bounds {k : ℕ} (i : Fin k) (base width : ℕ) (hw : 0 < width) :
    base ≤ base + i.val * width ∧
      base + i.val * width ≤ base + (i.val + 1) * width - 1 ∧
      base + (i.val + 1) * width - 1 ≤ base + k * width - 1 := by
  have h₁ : (i.val + 1) * width ≤ k * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.add_mul, one_mul] at *
  omega

theorem combine_rankBands {n k : ℕ} {r σ : ℝ} (base width : ℕ) (hw : 0 < width)
    (rev : Bool) (e : (Leaf n → ℤ) →+ ℤ) (f : Fin k → TermSeries n)
    (hf : ∀ i : Fin k, termBetween e (rankExponent (base + (digitOrder rev i).val * width))
      (rankExponent (base + ((digitOrder rev i).val + 1) * width - 1)) (f i))
    (hk : 0 < k) :
    termBetween e (rankExponent base) (rankExponent (base + k * width - 1))
      (combineChildren r σ (List.ofFn f)) := by
  have hbase : base ≤ base + k * width - 1 := by
    have hm : 0 < k * width := Nat.mul_pos hk hw
    omega
  cases rev with
  | false =>
      let F (i : Fin k) : RangedSeries n :=
        (rankExponent (base + i.val * width),
          rankExponent (base + (i.val + 1) * width - 1), f i)
      let l := List.ofFn F
      have hMap : l.map (fun x => x.2.2) = List.ofFn f := by simp [l,F,Function.comp_def]
      have hP : l.Pairwise orderedSeries := by
        apply List.pairwise_ofFn.mpr
        intro i j hij
        apply rankExponent_mono
        have hm : (i.val + 1) * width ≤ j.val * width :=
          Nat.mul_le_mul_right width (Nat.succ_le_of_lt hij)
        omega
      rw [← hMap]
      refine combineChildren_between e l (rankExponent_mono hbase) hP ?_ ?_ ?_
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact rankExponent_mono (band_bounds i base width hw).1
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨rankExponent_mono (band_bounds i base width hw).2.1,
          rankExponent_mono (band_bounds i base width hw).2.2⟩
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact hf i
  | true =>
      let F (i : Fin k) : RangedSeries n :=
        (-rankExponent (base + ((digitOrder true i).val + 1) * width - 1),
          -rankExponent (base + (digitOrder true i).val * width), f i)
      let l := List.ofFn F
      have hMap : l.map (fun x => x.2.2) = List.ofFn f := by simp [l,F,Function.comp_def]
      have hP : l.Pairwise orderedSeries := by
        apply List.pairwise_ofFn.mpr
        intro i j hij
        apply neg_le_neg
        apply rankExponent_mono
        have h : (digitOrder true j).val < (digitOrder true i).val := digitOrder_desc hij
        have hm : ((digitOrder true j).val + 1) * width ≤ (digitOrder true i).val * width :=
          Nat.mul_le_mul_right width (Nat.succ_le_of_lt h)
        omega
      have hN := combineChildren_between (-e) l (r:=r) (σ:=σ)
        (neg_le_neg (rankExponent_mono hbase)) hP (lower := -rankExponent (base+k*width-1))
        (upper := -rankExponent base) ?_ ?_ ?_
      · rw [hMap] at hN
        intro t ht
        have hh := hN t ht
        change -rankExponent (base + k * width - 1) ≤ -e t.labels ∧
          -e t.labels ≤ -rankExponent base at hh
        omega
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact neg_le_neg (rankExponent_mono (band_bounds (digitOrder true i) base width hw).2.2)
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨neg_le_neg (rankExponent_mono (band_bounds (digitOrder true i) base width hw).2.1),
          neg_le_neg (rankExponent_mono (band_bounds (digitOrder true i) base width hw).1)⟩
      · intro x hx t ht
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        have h := hf i t ht
        change -rankExponent (base + ((digitOrder true i).val + 1) * width - 1) ≤
          -e t.labels ∧ -e t.labels ≤ -rankExponent (base + (digitOrder true i).val * width)
        omega

end Tridisk.Ray

