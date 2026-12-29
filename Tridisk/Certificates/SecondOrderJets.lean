import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Value, gradient, and three Hessian entries for two real variables. The
product and reciprocal formulas are verified as iterated derivatives. -/

namespace Tridisk.Certificates

structure TwoJet (α : Type*) where
  value : α
  dx : α
  dy : α
  dxx : α
  dxy : α
  dyy : α

namespace TwoJet

def const {α : Type*} [Zero α] (a : α) : TwoJet α := ⟨a, 0, 0, 0, 0, 0⟩

def add {α : Type*} [Add α] (a b : TwoJet α) : TwoJet α :=
  ⟨a.value + b.value, a.dx + b.dx, a.dy + b.dy,
    a.dxx + b.dxx, a.dxy + b.dxy, a.dyy + b.dyy⟩

def neg {α : Type*} [Neg α] (a : TwoJet α) : TwoJet α :=
  ⟨-a.value, -a.dx, -a.dy, -a.dxx, -a.dxy, -a.dyy⟩

def mul {α : Type*} [Add α] [Mul α] [OfNat α 2] (a b : TwoJet α) : TwoJet α :=
  ⟨a.value * b.value, a.value * b.dx + a.dx * b.value, a.value * b.dy + a.dy * b.value,
    a.value * b.dxx + 2 * a.dx * b.dx + a.dxx * b.value,
    a.value * b.dxy + a.dx * b.dy + a.dy * b.dx + a.dxy * b.value,
    a.value * b.dyy + 2 * a.dy * b.dy + a.dyy * b.value⟩

def recip {α : Type*} [Neg α] [Sub α] [Inv α] [Mul α] [Pow α ℕ] [OfNat α 2]
    (a : TwoJet α) : TwoJet α :=
  let q := a.value⁻¹
  let q₂ := q ^ 2
  let q₃ := q * q₂
  ⟨q, -q₂ * a.dx, -q₂ * a.dy, 2 * q₃ * a.dx ^ 2 - q₂ * a.dxx,
    2 * q₃ * a.dx * a.dy - q₂ * a.dxy, 2 * q₃ * a.dy ^ 2 - q₂ * a.dyy⟩

/-- Each field is a derivative of the indicated preceding field along a
coordinate line through the base point. -/
structure ValidAt (f : ℝ → ℝ → TwoJet ℝ) (x y : ℝ) : Prop where
  dx : HasDerivAt (fun t => (f t y).value) (f x y).dx x
  dy : HasDerivAt (fun t => (f x t).value) (f x y).dy y
  dxx : HasDerivAt (fun t => (f t y).dx) (f x y).dxx x
  dxy : HasDerivAt (fun t => (f x t).dx) (f x y).dxy y
  dyy : HasDerivAt (fun t => (f x t).dy) (f x y).dyy y

theorem validAt_const (c x y : ℝ) : ValidAt (fun _ _ => const c) x y :=
  ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem validAt_x (x y : ℝ) : ValidAt (fun X _ => ⟨X, 1, 0, 0, 0, 0⟩) x y :=
  ⟨hasDerivAt_id _, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem validAt_y (x y : ℝ) : ValidAt (fun _ Y => ⟨Y, 0, 1, 0, 0, 0⟩) x y :=
  ⟨hasDerivAt_const _ _, hasDerivAt_id _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem ValidAt.add {f g : ℝ → ℝ → TwoJet ℝ} {x y : ℝ} (hf : ValidAt f x y)
    (hg : ValidAt g x y) : ValidAt (fun u v => (f u v).add (g u v)) x y :=
  ⟨hf.dx.add hg.dx, hf.dy.add hg.dy, hf.dxx.add hg.dxx,
    hf.dxy.add hg.dxy, hf.dyy.add hg.dyy⟩

theorem ValidAt.neg {f : ℝ → ℝ → TwoJet ℝ} {x y : ℝ} (hf : ValidAt f x y) :
    ValidAt (fun u v => (f u v).neg) x y :=
  ⟨hf.dx.neg, hf.dy.neg, hf.dxx.neg, hf.dxy.neg, hf.dyy.neg⟩

theorem ValidAt.mul {f g : ℝ → ℝ → TwoJet ℝ} {x y : ℝ} (hf : ValidAt f x y)
    (hg : ValidAt g x y) : ValidAt (fun u v => (f u v).mul (g u v)) x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert hf.dx.mul hg.dx using 1
    dsimp [TwoJet.mul]
    ring
  · convert hf.dy.mul hg.dy using 1
    dsimp [TwoJet.mul]
    ring
  · convert (hf.dx.mul hg.dxx).add (hf.dxx.mul hg.dx) using 1
    dsimp [TwoJet.mul]
    ring
  · convert (hf.dy.mul hg.dxy).add (hf.dxy.mul hg.dy) using 1
    dsimp [TwoJet.mul]
    ring
  · convert (hf.dy.mul hg.dyy).add (hf.dyy.mul hg.dy) using 1
    dsimp [TwoJet.mul]
    ring

theorem ValidAt.recip {f : ℝ → ℝ → TwoJet ℝ} {x y : ℝ} (hf : ValidAt f x y)
    (hn : (f x y).value ≠ 0) : ValidAt (fun u v => (f u v).recip) x y := by
  have hx := hf.dx.inv hn
  have hy := hf.dy.inv hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert hx using 1
    dsimp [TwoJet.recip]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · convert hy using 1
    dsimp [TwoJet.recip]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · convert ((hx.pow 2).neg.mul hf.dxx) using 1
    dsimp [TwoJet.recip]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · convert ((hy.pow 2).neg.mul hf.dxy) using 1
    dsimp [TwoJet.recip]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · convert ((hy.pow 2).neg.mul hf.dyy) using 1
    dsimp [TwoJet.recip]
    simp only [div_eq_mul_inv, inv_pow]
    ring

end TwoJet
end Tridisk.Certificates
