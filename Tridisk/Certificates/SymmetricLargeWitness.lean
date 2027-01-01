import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact rational dual witnesses for the large-mean permutation-symmetric chart. -/

namespace Tridisk.SymmetricLarge

open scoped BigOperators

abbrev QC := ℚ × ℚ
abbrev Form := Fin 4 → QC

def qadd (x y : QC) : QC := (x.1+y.1,x.2+y.2)
def qsub (x y : QC) : QC := (x.1-y.1,x.2-y.2)
def qmul (x y : QC) : QC := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def qscale (a : ℚ) (x : QC) : QC := (a*x.1,a*x.2)
def qtoC (x : QC) : ℂ := ⟨x.1,x.2⟩
def qsq (x : QC) : ℚ := x.1^2+x.2^2

@[simp] theorem qtoC_add (x y : QC) : qtoC (qadd x y)=qtoC x+qtoC y := by
  apply Complex.ext <;> simp [qtoC,qadd]
@[simp] theorem qtoC_sub (x y : QC) : qtoC (qsub x y)=qtoC x-qtoC y := by
  apply Complex.ext <;> simp [qtoC,qsub]
@[simp] theorem qtoC_mul (x y : QC) : qtoC (qmul x y)=qtoC x*qtoC y := by
  apply Complex.ext <;> simp [qtoC,qmul,Complex.mul_re,Complex.mul_im]
@[simp] theorem qtoC_scale (a : ℚ) (x : QC) :
    qtoC (qscale a x)=((a : ℝ) : ℂ)*qtoC x := by
  apply Complex.ext <;> simp [qtoC,qscale,Complex.mul_re,Complex.mul_im]

def weight (i : Fin 4) : ℚ := if i=3 then 5/4 else 1

noncomputable def evaluation (z w : ℂ) : Fin 4 → ℂ :=
  ![1,z*(2+w)/3,(z*(2+w)/3)^2,2*z^2*(w-1)^2/9]

def atom (z w r : QC) : Form :=
  let v := qscale (1/3) (qmul z (qadd (2,0) w))
  let d := qsub w (1,0)
  let k := qscale (2/9) (qmul (qmul z z) (qmul d d))
  fun i => qmul r (![ (1,0),v,qmul v v,k] i)

theorem atom_cast (z w r : QC) (i : Fin 4) :
    qtoC (atom z w r i)=qtoC r*evaluation (qtoC z) (qtoC w) i := by
  have h₁ : qtoC (1,0)=1 := by apply Complex.ext <;> norm_num [qtoC]
  have h₂ : qtoC (2,0)=2 := by apply Complex.ext <;> norm_num [qtoC]
  fin_cases i <;> simp [atom,evaluation,h₁,h₂] <;> left <;> ring

private theorem norm_one_of_qsq (z : QC) (h : qsq z=1) : ‖qtoC z‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h' : ((z.1:ℝ)^2+(z.2:ℝ)^2)=1 := by exact_mod_cast h
  simpa [qtoC,pow_two] using h'

noncomputable def pairing (C : Fin 4 → ℂ) (F : Form) : ℝ :=
  ∑ i, (C i*qtoC (F i)).re

structure WeightedAtom where
  z : QC
  w : QC
  r : QC
  mass : ℚ

def good (a : WeightedAtom) : Bool :=
  decide (0 ≤ a.mass ∧ qsq a.z=1 ∧ qsq a.w=1 ∧ qsq a.r=1)

def atomSum (L : List WeightedAtom) (i : Fin 4) : QC :=
  L.foldr (fun a acc => qadd (qscale a.mass (atom a.z a.w a.r i)) acc) (0,0)

def totalMass (L : List WeightedAtom) : ℚ := L.foldr (fun a acc => a.mass+acc) 0

def residue (F : Form) (L : List WeightedAtom) : Form :=
  fun i => qsub (F i) (atomSum L i)

def cost (F : Form) (L : List WeightedAtom) : ℚ :=
  totalMass L + ∑ i, weight i*(|(residue F L i).1|+|(residue F L i).2|)

def check (cap : ℚ) (F : Form) (L : List WeightedAtom) : Bool :=
  L.all good && decide (cost F L ≤ cap)

def coeffBound (C : Fin 4 → ℂ) (S : ℝ) : Prop :=
  ∀ i, ‖C i‖ ≤ (weight i : ℝ)*S

def torusBound (C : Fin 4 → ℂ) (S : ℝ) : Prop :=
  ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 → ‖∑ i, C i*evaluation z w i‖ ≤ S

private theorem pairing_qadd (C : Fin 4 → ℂ) (F G : Form) :
    pairing C (fun i => qadd (F i) (G i)) = pairing C F + pairing C G := by
  simp only [pairing,qtoC_add,mul_add,Complex.add_re,Finset.sum_add_distrib]

private theorem pairing_qscale (C : Fin 4 → ℂ) (a : ℚ) (F : Form) :
    pairing C (fun i => qscale a (F i)) = (a : ℝ)*pairing C F := by
  simp only [pairing,qtoC_scale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_comm (C i) ((a : ℝ) : ℂ), mul_assoc, Complex.mul_re]
  simp

private theorem atom_pairing_le (C : Fin 4 → ℂ) (S : ℝ) (hT : torusBound C S)
    (a : WeightedAtom) (h : good a = true) : pairing C (atom a.z a.w a.r) ≤ S := by
  obtain ⟨_,hz,hw,hr⟩ : 0 ≤ a.mass ∧ qsq a.z=1 ∧ qsq a.w=1 ∧ qsq a.r=1 :=
    of_decide_eq_true h
  have he : pairing C (atom a.z a.w a.r) =
      (qtoC a.r * (∑ i, C i*evaluation (qtoC a.z) (qtoC a.w) i)).re := by
    have hc (i : Fin 4) : C i * (qtoC a.r * evaluation (qtoC a.z) (qtoC a.w) i) =
        qtoC a.r * (C i * evaluation (qtoC a.z) (qtoC a.w) i) := by ring
    simp only [pairing,atom_cast,hc,Finset.mul_sum]
    simpa only [Complex.reCLM_apply] using
      (map_sum Complex.reCLM (fun i : Fin 4 =>
        qtoC a.r * (C i * evaluation (qtoC a.z) (qtoC a.w) i)) Finset.univ).symm
  rw [he]
  have H := hT _ _ (norm_one_of_qsq _ hz) (norm_one_of_qsq _ hw)
  exact (Complex.re_le_norm _).trans (by rw [norm_mul,norm_one_of_qsq _ hr,one_mul]; exact H)

private theorem sum_pairing_le (C : Fin 4 → ℂ) (S : ℝ) (hT : torusBound C S)
    (L : List WeightedAtom) (h : L.all good = true) :
    pairing C (atomSum L) ≤ (totalMass L : ℝ)*S := by
  induction L with
  | nil => simp [pairing,atomSum,qtoC,totalMass]
  | cons a L ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hp : 0 ≤ (a.mass : ℝ) := by
      have h' : 0 ≤ a.mass ∧ qsq a.z=1 ∧ qsq a.w=1 ∧ qsq a.r=1 := of_decide_eq_true h.1
      exact_mod_cast h'.1
    change pairing C (fun i => qadd (qscale a.mass (atom a.z a.w a.r i)) (atomSum L i)) ≤ _
    rw [pairing_qadd,pairing_qscale]
    simp only [totalMass,List.foldr_cons,Rat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (atom_pairing_le C S hT a h.1) hp) (ih h.2)

private theorem pairing_residual_bound (C : Fin 4 → ℂ) (S : ℝ) (hC : coeffBound C S)
    (F : Form) :
    pairing C F ≤ ((∑ i, weight i * (|(F i).1| + |(F i).2|) : ℚ) : ℝ)*S := by
  push_cast
  rw [pairing,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := (Complex.abs_re_le_norm (C i)).trans (hC i)
  have h₂ := (Complex.abs_im_le_norm (C i)).trans (hC i)
  have hb₁ : (C i).re * ((F i).1 : ℝ) ≤ ((weight i : ℝ)*S) * |((F i).1 : ℝ)| := by
    calc
      _ ≤ |(C i).re| * |((F i).1 : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hb₂ : -((C i).im * ((F i).2 : ℝ)) ≤ ((weight i : ℝ)*S) * |((F i).2 : ℝ)| := by
    calc
      _ ≤ |(C i).im| * |((F i).2 : ℝ)| := by rw [← abs_mul, ← abs_neg]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  simp only [qtoC,Complex.mul_re,Rat.cast_abs,Rat.cast_mul,Rat.cast_add]
  linarith only [hb₁,hb₂]

theorem pairing_le_of_check (C : Fin 4 → ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hC : coeffBound C S) (hT : torusBound C S)
    (cap : ℚ) (F : Form) (L : List WeightedAtom) (h : check cap F L = true) :
    pairing C F ≤ (cap : ℝ)*S := by
  obtain ⟨hg,hq⟩ := Bool.and_eq_true_iff.mp h
  have hcost : cost F L ≤ cap := of_decide_eq_true hq
  have hh : pairing C (atomSum L) + pairing C (residue F L) = pairing C F := by
    rw [← pairing_qadd]
    congr 1
    funext i
    simp [residue,qadd,qsub]
  have hsum := add_le_add (sum_pairing_le C S hT L hg)
    (pairing_residual_bound C S hC (residue F L))
  rw [hh,← add_mul,← Rat.cast_add] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) hS)

end Tridisk.SymmetricLarge
