import Tridisk.Certificates.IntervalArithmetic

/-! Complex interval operations and coverage of finite subdivisions of
real boxes. Every operation uses the same fixed integer scale. -/

namespace Tridisk.Certificates

structure ComplexInterval where
  re : Interval
  im : Interval

namespace ComplexInterval

def Encloses (a : ComplexInterval) (s : ℤ) (z : ℂ) : Prop :=
  a.re.Encloses s z.re ∧ a.im.Encloses s z.im

def add (a b : ComplexInterval) : ComplexInterval := ⟨a.re.add b.re, a.im.add b.im⟩

def neg (a : ComplexInterval) : ComplexInterval := ⟨a.re.neg, a.im.neg⟩

def mul (s : ℤ) (a b : ComplexInterval) : ComplexInterval :=
  ⟨(Interval.mul s a.re b.re).sub (Interval.mul s a.im b.im), (Interval.mul s a.re b.im).add (Interval.mul s a.im b.re)⟩

def normSq (s : ℤ) (a : ComplexInterval) : Interval := (Interval.sq s a.re).add (Interval.sq s a.im)

theorem encloses_add {a b : ComplexInterval} {s : ℤ} {z w : ℂ}
    (hz : a.Encloses s z) (hw : b.Encloses s w) : (a.add b).Encloses s (z + w) :=
  ⟨Interval.encloses_add hz.1 hw.1, Interval.encloses_add hz.2 hw.2⟩

theorem encloses_neg {a : ComplexInterval} {s : ℤ} {z : ℂ}
    (hz : a.Encloses s z) : a.neg.Encloses s (-z) :=
  ⟨Interval.encloses_neg hz.1, Interval.encloses_neg hz.2⟩

theorem encloses_mul {a b : ComplexInterval} {s : ℤ} {z w : ℂ}
    (hs : 0 < s) (hz : a.Encloses s z) (hw : b.Encloses s w) : (mul s a b).Encloses s (z * w) :=
  ⟨Interval.encloses_sub (Interval.encloses_mul hs hz.1 hw.1) (Interval.encloses_mul hs hz.2 hw.2),
    Interval.encloses_add (Interval.encloses_mul hs hz.1 hw.2)
      (Interval.encloses_mul hs hz.2 hw.1)⟩

theorem encloses_normSq {a : ComplexInterval} {s : ℤ} {z : ℂ} (hs : 0 < s)
    (hz : a.Encloses s z) : (normSq s a).Encloses s (Complex.normSq z) := by
  simpa only [normSq, Complex.normSq_apply, ← pow_two] using
    Interval.encloses_add (Interval.encloses_sq hs hz.1) (Interval.encloses_sq hs hz.2)

end ComplexInterval

abbrev Box (d : ℕ) := Fin d → Interval

def Box.Encloses {d : ℕ} (a : Box d) (s : ℤ) (x : Fin d → ℝ) : Prop :=
  ∀ i, (a i).Encloses s (x i)

inductive BoxTree (d : ℕ)
  | leaf
  | branch (coord : Fin d) (cut : ℤ) (left right : BoxTree d)

namespace BoxTree

def leaves {d : ℕ} : BoxTree d → Box d → List (Box d)
  | .leaf, a => [a]
  | .branch i m l r, a =>
    l.leaves (Function.update a i ⟨(a i).lower, m⟩) ++
      r.leaves (Function.update a i ⟨m, (a i).upper⟩)

theorem covered {d : ℕ} (tree : BoxTree d) {a : Box d} {s : ℤ} {x : Fin d → ℝ}
    (hx : a.Encloses s x) : ∃ b ∈ tree.leaves a, b.Encloses s x := by
  induction tree generalizing a with
  | leaf => exact ⟨a, by simp [leaves], hx⟩
  | branch i m l r ihl ihr =>
    rcases Interval.encloses_split m (hx i) with hl | hr
    · have h : Box.Encloses (Function.update a i ⟨(a i).lower, m⟩) s x := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa using hl
        · simpa [Function.update_of_ne hj] using hx j
      obtain ⟨b, hb, hbx⟩ := ihl h
      exact ⟨b, by simp [leaves, hb], hbx⟩
    · have h : Box.Encloses (Function.update a i ⟨m, (a i).upper⟩) s x := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa using hr
        · simpa [Function.update_of_ne hj] using hx j
      obtain ⟨b, hb, hbx⟩ := ihr h
      exact ⟨b, by simp [leaves, hb], hbx⟩

/-- A property verified on every accepted leaf holds on the parent box. -/
theorem certify {d : ℕ} (tree : BoxTree d) (accept : Box d → Bool) {a : Box d} {s : ℤ}
    (h : (tree.leaves a).all accept = true) (P : (Fin d → ℝ) → Prop)
    (hs : ∀ b, accept b = true → ∀ x, b.Encloses s x → P x) :
    ∀ x, a.Encloses s x → P x := by
  intro x hx
  obtain ⟨b, hb, hbx⟩ := tree.covered hx
  exact hs b (List.all_eq_true.mp h b hb) x hbx

end BoxTree
end Tridisk.Certificates
