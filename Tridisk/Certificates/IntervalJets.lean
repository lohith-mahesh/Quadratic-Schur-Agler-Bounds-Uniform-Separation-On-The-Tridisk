import Tridisk.Certificates.IntervalArithmetic
import Tridisk.Certificates.SecondOrderJets

/-! Outward enclosure of the checked two-variable derivative formulas. -/
namespace Tridisk.Certificates

abbrev IntervalJet := TwoJet Interval

namespace IntervalJet

def Encloses (a : IntervalJet) (s : ℤ) (b : TwoJet ℝ) : Prop :=
  a.value.Encloses s b.value ∧ a.dx.Encloses s b.dx ∧ a.dy.Encloses s b.dy ∧
    a.dxx.Encloses s b.dxx ∧ a.dxy.Encloses s b.dxy ∧ a.dyy.Encloses s b.dyy

def constant (I : Interval) : IntervalJet :=
  ⟨I, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def variableX (s : ℤ) (I : Interval) : IntervalJet :=
  ⟨I, ⟨s, s⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def variableY (s : ℤ) (I : Interval) : IntervalJet :=
  ⟨I, ⟨0, 0⟩, ⟨s, s⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def add (a b : IntervalJet) : IntervalJet :=
  ⟨a.value.add b.value, a.dx.add b.dx, a.dy.add b.dy, a.dxx.add b.dxx,
    a.dxy.add b.dxy, a.dyy.add b.dyy⟩

def neg (a : IntervalJet) : IntervalJet :=
  ⟨a.value.neg, a.dx.neg, a.dy.neg, a.dxx.neg, a.dxy.neg, a.dyy.neg⟩

def mul (s : ℤ) (a b : IntervalJet) : IntervalJet :=
  let m := Interval.mul s
  let two := Interval.encloseRational s 2 1
  ⟨m a.value b.value, (m a.value b.dx).add (m a.dx b.value),
    (m a.value b.dy).add (m a.dy b.value),
    ((m a.value b.dxx).add (m (m two a.dx) b.dx)).add (m a.dxx b.value),
    (((m a.value b.dxy).add (m a.dx b.dy)).add (m a.dy b.dx)).add (m a.dxy b.value),
    ((m a.value b.dyy).add (m (m two a.dy) b.dy)).add (m a.dyy b.value)⟩

def recip (s : ℤ) (a : IntervalJet) : IntervalJet :=
  let q := Interval.recip s a.value
  let q₂ := Interval.sq s q
  let m := Interval.mul s
  let t := m (Interval.encloseRational s 2 1) (m q q₂)
  ⟨q, m q₂.neg a.dx, m q₂.neg a.dy,
    (m t (Interval.sq s a.dx)).sub (m q₂ a.dxx),
    (m (m t a.dx) a.dy).sub (m q₂ a.dxy),
    (m t (Interval.sq s a.dy)).sub (m q₂ a.dyy)⟩

theorem encloses_constant {I : Interval} {a : ℝ} {s : ℤ} (ha : I.Encloses s a) :
    (constant I).Encloses s (TwoJet.const a) := by
  simpa [constant, Encloses, Interval.Encloses, TwoJet.const] using ha

theorem encloses_variableX {I : Interval} {x : ℝ} {s : ℤ} (hx : I.Encloses s x) :
    (variableX s I).Encloses s ⟨x, 1, 0, 0, 0, 0⟩ := by
  simpa [variableX, Encloses, Interval.Encloses] using hx

theorem encloses_variableY {I : Interval} {x : ℝ} {s : ℤ} (hx : I.Encloses s x) :
    (variableY s I).Encloses s ⟨x, 0, 1, 0, 0, 0⟩ := by
  simpa [variableY, Encloses, Interval.Encloses] using hx

theorem encloses_add {a b : IntervalJet} {u v : TwoJet ℝ} {s : ℤ}
    (ha : a.Encloses s u) (hb : b.Encloses s v) : (add a b).Encloses s (u.add v) := by
  obtain ⟨a₀, aₓ, aᵧ, aₓₓ, aₓᵧ, aᵧᵧ⟩ := ha
  obtain ⟨b₀, bₓ, bᵧ, bₓₓ, bₓᵧ, bᵧᵧ⟩ := hb
  exact ⟨Interval.encloses_add a₀ b₀, Interval.encloses_add aₓ bₓ,
    Interval.encloses_add aᵧ bᵧ, Interval.encloses_add aₓₓ bₓₓ,
    Interval.encloses_add aₓᵧ bₓᵧ, Interval.encloses_add aᵧᵧ bᵧᵧ⟩

theorem encloses_neg {a : IntervalJet} {u : TwoJet ℝ} {s : ℤ}
    (ha : a.Encloses s u) : (neg a).Encloses s u.neg := by
  obtain ⟨a₀, aₓ, aᵧ, aₓₓ, aₓᵧ, aᵧᵧ⟩ := ha
  exact ⟨Interval.encloses_neg a₀, Interval.encloses_neg aₓ, Interval.encloses_neg aᵧ,
    Interval.encloses_neg aₓₓ, Interval.encloses_neg aₓᵧ, Interval.encloses_neg aᵧᵧ⟩

theorem encloses_mul {a b : IntervalJet} {u v : TwoJet ℝ} {s : ℤ} (hs : 0 < s)
    (ha : a.Encloses s u) (hb : b.Encloses s v) : (mul s a b).Encloses s (u.mul v) := by
  obtain ⟨a₀, aₓ, aᵧ, aₓₓ, aₓᵧ, aᵧᵧ⟩ := ha
  obtain ⟨b₀, bₓ, bᵧ, bₓₓ, bₓᵧ, bᵧᵧ⟩ := hb
  have ht : (Interval.encloseRational s 2 1).Encloses s 2 := by
    simpa using Interval.encloses_rational s 2 1 (by decide)
  let m := fun {a b : Interval} {x y : ℝ} => @Interval.encloses_mul a b s x y hs
  let p := fun {a b : Interval} {x y : ℝ} => @Interval.encloses_add a b s x y
  exact ⟨m a₀ b₀, p (m a₀ bₓ) (m aₓ b₀),
    p (m a₀ bᵧ) (m aᵧ b₀),
    p (p (m a₀ bₓₓ) (m (m ht aₓ) bₓ))
      (m aₓₓ b₀),
    p (p (p (m a₀ bₓᵧ) (m aₓ bᵧ))
      (m aᵧ bₓ)) (m aₓᵧ b₀),
    p (p (m a₀ bᵧᵧ) (m (m ht aᵧ) bᵧ))
      (m aᵧᵧ b₀)⟩

theorem encloses_recip {a : IntervalJet} {u : TwoJet ℝ} {s : ℤ} (hs : 0 < s)
    (hp : 0 < a.value.lower) (ha : a.Encloses s u) : (recip s a).Encloses s u.recip := by
  obtain ⟨a₀, aₓ, aᵧ, aₓₓ, aₓᵧ, aᵧᵧ⟩ := ha
  have hq := Interval.encloses_recip hs hp a₀
  have hq₂ := Interval.encloses_sq hs hq
  have ht : (Interval.encloseRational s 2 1).Encloses s 2 := by
    simpa using Interval.encloses_rational s 2 1 (by decide)
  have hk := Interval.encloses_mul hs ht (Interval.encloses_mul hs hq hq₂)
  refine ⟨hq, Interval.encloses_mul hs (Interval.encloses_neg hq₂) aₓ,
    Interval.encloses_mul hs (Interval.encloses_neg hq₂) aᵧ, ?_, ?_, ?_⟩
  · exact Interval.encloses_sub (Interval.encloses_mul hs hk (Interval.encloses_sq hs aₓ))
      (Interval.encloses_mul hs hq₂ aₓₓ)
  · exact Interval.encloses_sub (Interval.encloses_mul hs (Interval.encloses_mul hs hk aₓ) aᵧ)
      (Interval.encloses_mul hs hq₂ aₓᵧ)
  · exact Interval.encloses_sub (Interval.encloses_mul hs hk (Interval.encloses_sq hs aᵧ))
      (Interval.encloses_mul hs hq₂ aᵧᵧ)

end IntervalJet
end Tridisk.Certificates
