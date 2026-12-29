import Tridisk.Foundations.Norms
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A local complex power series on a finite polydisk has canonical
homogeneous polynomial blocks. The diagonal, not the entire multilinear
representative, is uniquely determined. -/

namespace Tridisk.FiniteMoments

open scoped BigOperators
open Filter

abbrev Coordinates (d : ℕ) := Fin d → ℂ

def OpenPolydisk (d : ℕ) : Set (Coordinates d) := {z | ∀ i, ‖z i‖ < 1}

theorem isOpen_openPolydisk (d : ℕ) : IsOpen (OpenPolydisk d) := by
  have h : OpenPolydisk d = ⋂ i : Fin d, {z : Coordinates d | ‖z i‖ < 1} := by
    ext z
    simp [OpenPolydisk]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

theorem zero_mem_openPolydisk (d : ℕ) : (0 : Coordinates d) ∈ OpenPolydisk d := by
  intro i
  simp

/-- The degree-`n` polynomial obtained by evaluating the multilinear term
on coordinate basis vectors and expanding the diagonal. -/
noncomputable def multilinearBlock {d n : ℕ} (A : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => Coordinates d) ℂ) : Polynomial d :=
  ∑ w : Fin n → Fin d, MvPolynomial.C (A (fun i => Pi.single (w i) 1)) *
    ∏ i, MvPolynomial.X (w i)

theorem multilinearBlock_homogeneous {d n : ℕ} (A : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => Coordinates d) ℂ) : (multilinearBlock A).IsHomogeneous n := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro w _
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (MvPolynomial.X (w i) : Polynomial d)) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X ℂ (w i))
  simpa using h.C_mul (A (fun i => Pi.single (w i) 1))

theorem eval_multilinearBlock {d n : ℕ} (A : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => Coordinates d) ℂ) (z : Coordinates d) :
    MvPolynomial.eval z (multilinearBlock A) = A (fun _ => z) := by
  classical
  have hz : (∑ j : Fin d, z j • (Pi.single j (1 : ℂ) : Coordinates d)) = z := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have h := A.toMultilinearMap.map_sum (fun (_ : Fin n) (j : Fin d) =>
    z j • (Pi.single j (1 : ℂ) : Coordinates d))
  simp only [hz, ContinuousMultilinearMap.coe_coe] at h
  rw [h]
  simp only [multilinearBlock, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Taylor blocks for a chosen multilinear representative at the origin. -/
noncomputable def powerSeriesBlocks {d : ℕ}
    (p : FormalMultilinearSeries ℂ (Coordinates d) ℂ) : ℕ → Polynomial d :=
  fun n => multilinearBlock (p n)

theorem powerSeriesBlocks_homogeneous {d : ℕ}
    (p : FormalMultilinearSeries ℂ (Coordinates d) ℂ) (n : ℕ) :
    (powerSeriesBlocks p n).IsHomogeneous n := multilinearBlock_homogeneous (p n)

@[simp] theorem eval_powerSeriesBlocks {d : ℕ} (p : FormalMultilinearSeries ℂ (Coordinates d) ℂ)
    (n : ℕ) (z : Coordinates d) :
    MvPolynomial.eval z (powerSeriesBlocks p n) = p n (fun _ => z) :=
  eval_multilinearBlock (p n) z


/-- Different local representatives of one analytic germ give the same
homogeneous polynomials, including when their off-diagonal terms differ. -/
theorem powerSeriesBlocks_eq_of_hasFPowerSeriesAt {d : ℕ}
    {f g : Coordinates d → ℂ} {p q : FormalMultilinearSeries ℂ (Coordinates d) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (he : f =ᶠ[nhds 0] g) : powerSeriesBlocks p = powerSeriesBlocks q := by
  have hsub : HasFPowerSeriesAt (0 : Coordinates d → ℂ) (p - q) 0 := by
    refine (hp.sub hq).congr ?_
    filter_upwards [he] with z hz
    change f z - g z = 0
    exact sub_eq_zero.mpr hz
  funext n
  apply MvPolynomial.funext
  intro z
  simp only [eval_powerSeriesBlocks]
  exact sub_eq_zero.mp (hsub.apply_eq_zero n z)

end Tridisk.FiniteMoments
