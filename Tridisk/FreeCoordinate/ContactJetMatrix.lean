import Tridisk.FreeCoordinate.PeakAngularMatrix
import Tridisk.FreeCoordinate.HeightJacobianCertificate
import Tridisk.Certificates.ContactMinorData

/-! Symbolic entries of the five-jet matrix in the original canonical
contact coordinates. The same expression is used for interval replay. -/

namespace Tridisk.FreeCoordinate

open Certificates.ContactMinor
open scoped ComplexConjugate

private def pairNeg (a : Pair) : Pair := (.neg a.1,.neg a.2)

private theorem eval_pairNeg (t : Fin 3 → ℝ) (a : Pair) :
    evalPair t (pairNeg a) = -evalPair t a := rfl

private def pairPower (a : Pair) : ℕ → Pair
  | 0 => pair 1 0
  | n+1 => mulPair (pairPower a n) a

private theorem eval_pairPower (t : Fin 3 → ℝ) (a : Pair) (n : ℕ) :
    evalPair t (pairPower a n) = (evalPair t a)^n := by
  induction n with
  | zero => rw [pairPower,eval_pair,pow_zero]; apply Complex.ext <;> simp
  | succ n ih => rw [pairPower,eval_mulPair,ih,pow_succ]

private def cayleyPair (i : Fin 3) : Pair :=
  let u : Expr := .coordinate i
  let sq : Expr := .sq u
  let den : Expr := .recip (.add (integer 1) sq)
  let v : Pair := (.mul den (.add (integer 1) (.neg sq)),.mul den (.add u u))
  if i = 2 then v else pairNeg v

private theorem eval_cayleyPair (t : Fin 3 → ℝ) (i : Fin 3) :
    evalPair t (cayleyPair i) = chart (peakRotation 2 i) (t i) := by
  have he : peakRotation 2 i = if i = 2 then 0 else 2 := by fin_cases i <;> rfl
  rw [he,chart_cartesian]
  by_cases hi : i = 2 <;>
    apply Complex.ext <;>
    simp [cayleyPair,hi,evalPair,pairNeg,integer,Certificates.IntervalExpr.eval,turn,
      GaussianInt.toComplex_def',Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

private def orbitPair (k : Fin 4) : Fin 3 → Pair :=
  let x := cayleyPair
  ![x,![x 1,x 0,pairNeg (x 2)],fun i => conjugate (x i),
    ![conjugate (x 1),conjugate (x 0),conjugate (pairNeg (x 2))]] k

private theorem eval_orbitPair (t : Fin 3 → ℝ) (k : Fin 4) (i : Fin 3) :
    evalPair t (orbitPair k i) =
      heightContact (fun j => chart (peakRotation 2 j) (t j)) k i := by
  fin_cases k <;> fin_cases i <;>
    simp [orbitPair,heightContact,eval_pairNeg,eval_conjugate,eval_cayleyPair,Complex.star_def]

private def jetMonomialPair (x : Fin 3 → Pair) : Fin 10 → Pair :=
  ![pair 1 0,x 0,x 1,x 2,pairPower (x 0) 2,pairPower (x 1) 2,pairPower (x 2) 2,
    mulPair (x 0) (x 1),mulPair (x 0) (x 2),mulPair (x 1) (x 2)]

/-- The ten ordinary monomials in the manuscript's value-and-tangent basis order. -/
noncomputable def contactJetMonomial (x : Fin 3 → ℂ) : Fin 10 → ℂ :=
  ![1,x 0,x 1,x 2,x 0^2,x 1^2,x 2^2,x 0*x 1,x 0*x 2,x 1*x 2]

private theorem eval_jetMonomialPair (t : Fin 3 → ℝ) (x : Fin 3 → Pair) (j : Fin 10) :
    evalPair t (jetMonomialPair x j) = contactJetMonomial (fun i => evalPair t (x i)) j := by
  fin_cases j <;> simp [jetMonomialPair,contactJetMonomial,eval_pair,eval_pairPower,eval_mulPair]
  · apply Complex.ext <;> simp

private def jetDegree (j : Fin 10) : Fin 3 → ℤ :=
  (![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![2,0,0],![0,2,0],![0,0,2],
    ![1,1,0],![1,0,1],![0,1,1]] : Fin 10 → Fin 3 → ℤ) j

private def pPair (x : Fin 3 → Pair) : Pair :=
  let a := x 0
  let b := x 1
  let c := x 2
  let sc := fun n u => mulPair (.rational n 1000,.rational 0 1) u
  addPair (addPair (addPair (addPair (addPair (sc 167 (pair 1 0))
      (sc (-407) (addPair a b))) (sc 111 (addPair (pairPower a 2) (pairPower b 2))))
      (sc 22 (pairPower c 2))) (sc (-225) (mulPair a b)))
      (sc 180 (mulPair (addPair a (pairNeg b)) c))

private theorem eval_pPair (t : Fin 3 → ℝ) (x : Fin 3 → Pair) :
    evalPair t (pPair x) = peakDatumValue (fun i => evalPair t (x i)) := by
  simp only [pPair,eval_mulPair,eval_addPair,eval_pairNeg,eval_pairPower,eval_pair,
    peakDatumValue,manuscriptPinned_eval]
  have he (a : ℝ) : (⟨a,0⟩ : ℂ) = (a : ℂ) := rfl
  simp only [evalPair,Certificates.IntervalExpr.eval,he,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_ofNat]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

/-- Ordered real jet rows: complex contact value (two real rows),
then the three angular derivatives of the real contact support. -/
noncomputable def peakJetRow (z : Fin 3 → ℂ) (row : Fin 5) (j : Fin 10) : ℂ :=
  let c := conj (peakDatumValue z)*contactJetMonomial z j
  ![c,-Complex.I*c,Complex.I*(jetDegree j 0 : ℂ)*c,Complex.I*(jetDegree j 1 : ℂ)*c,
    Complex.I*(jetDegree j 2 : ℂ)*c] row

private def peakJetRowPair (z : Fin 3 → Pair) (row : Fin 5) (j : Fin 10) : Pair :=
  let c := mulPair (conjugate (pPair z)) (jetMonomialPair z j)
  ![c,mulPair (pair 0 (-1)) c,mulPair (pair 0 (jetDegree j 0)) c,
    mulPair (pair 0 (jetDegree j 1)) c,mulPair (pair 0 (jetDegree j 2)) c] row

private theorem eval_peakJetRowPair (t : Fin 3 → ℝ) (z : Fin 3 → Pair) (row : Fin 5) (j : Fin 10) :
    evalPair t (peakJetRowPair z row j) = peakJetRow (fun i => evalPair t (z i)) row j := by
  have hi (n : ℤ) : (⟨0,(n : ℝ)⟩ : ℂ) = Complex.I * (n : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hi₀ : (⟨0,-1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp
  fin_cases row <;> simp [peakJetRowPair,peakJetRow,eval_mulPair,eval_conjugate,eval_pPair,
    eval_jetMonomialPair,eval_pair,Complex.star_def,hi,hi₀,mul_assoc]

def peakJetEntryExpr (k : Fin 4) (row : Fin 5) (imaginary : Bool) (j : Fin 10) : Expr :=
  let z := peakJetRowPair (orbitPair k) row j
  if imaginary then .neg z.2 else z.1

theorem peakJetEntryExpr_evals (t : Fin 3 → ℝ) (k : Fin 4) (row : Fin 5)
    (imaginary : Bool) (j : Fin 10) :
    (peakJetEntryExpr k row imaginary j).eval t =
      let z := peakJetRow (heightContact (fun i => chart (peakRotation 2 i) (t i)) k) row j
      if imaginary then -z.im else z.re := by
  have h := eval_peakJetRowPair t (orbitPair k) row j
  simp_rw [eval_orbitPair] at h
  cases imaginary
  · exact congrArg Complex.re h
  · exact congrArg (fun z : ℂ => -z.im) h

/-- The degree of an ordinary jet monomial in a given variable. -/
def contactJetDegree (j : Fin 10) (i : Fin 3) : ℤ := jetDegree j i

theorem peakJetRow_formula (z : Fin 3 → ℂ) (row : Fin 5) (j : Fin 10) :
    peakJetRow z row j =
      let c := conj (peakDatumValue z)*contactJetMonomial z j
      ![c,-Complex.I*c,Complex.I*(contactJetDegree j 0 : ℂ)*c,
        Complex.I*(contactJetDegree j 1 : ℂ)*c,Complex.I*(contactJetDegree j 2 : ℂ)*c] row :=
  rfl

end Tridisk.FreeCoordinate
