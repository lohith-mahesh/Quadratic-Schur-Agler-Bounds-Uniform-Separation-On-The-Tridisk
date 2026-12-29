import Tridisk.MixedDegree.DiskDerivativeGap
import Tridisk.MixedDegree.DiskMobius

/-! Finite Blaschke products and the boundary orthogonality of a
quadratic expression composed with disk maps. -/

namespace Tridisk

open Complex
open scoped ComplexConjugate BigOperators

noncomputable def blaschkeFactor (c : ℂ) (z : ℂ) : ℂ :=
  diskMobius (conj c) 1 z

@[simp] theorem blaschkeFactor_zero (c : ℂ) : blaschkeFactor c 0 = conj c :=
  diskMobius_zero _ _

theorem blaschkeFactor_formula (c z : ℂ) :
    blaschkeFactor c z = (z + conj c) / (1 + c * z) := by
  simp only [blaschkeFactor, diskMobius, one_mul, mul_one, conj_conj, add_comm]

theorem differentiableOn_blaschkeFactor {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableOn ℂ (blaschkeFactor c) UnitDisk :=
  differentiableOn_diskMobius (by simpa) (by simp)

private theorem one_add_mul_ne_zero {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ UnitDisk) :
    1 + c * z ≠ 0 := by
  have h := diskMobius_denom_ne_zero (a := conj c) (b := 1) (by simpa)
    (by simp) ((mem_unitDisk_iff z).1 hz)
  simpa using h

private theorem one_add_mul_ne_zero_of_mem_unitCircle {c z : ℂ} (hc : ‖c‖ < 1)
    (hz : z ∈ UnitCircle) : 1 + c * z ≠ 0 :=
  one_add_mul_ne_zero hc ((mem_unitDisk_iff _).2 ((mem_unitCircle_iff _).1 hz).le)

private theorem mul_conj_eq_one_of_mem_unitCircle {z : ℂ} (hz : z ∈ UnitCircle) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, (mem_unitCircle_iff _).1 hz]
  norm_num

private theorem blaschke_numerator (c : ℂ) {z : ℂ} (hz : z ∈ UnitCircle) :
    z + conj c = z * conj (1 + c * z) := by
  rw [map_add, map_mul, map_one, mul_add, mul_one, mul_left_comm z, mul_conj_eq_one_of_mem_unitCircle hz,
    mul_one]

theorem blaschkeFactor_norm_one {c z : ℂ} (hc : ‖c‖ < 1) (hz : z ∈ UnitCircle) :
    ‖blaschkeFactor c z‖ = 1 := by
  rw [blaschkeFactor_formula, blaschke_numerator _ hz, norm_div, norm_mul,
    (mem_unitCircle_iff _).1 hz, one_mul, norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (one_add_mul_ne_zero_of_mem_unitCircle hc hz)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def keptDiskMap (K : Finset ι) (a b : ι → ℂ) (i : ι) (z : ℂ) : ℂ :=
  if i ∈ K then diskMobius (a i) (b i) z else a i

omit [Fintype ι] in
theorem differentiableOn_keptDiskMap (K : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1) (i : ι) :
    DifferentiableOn ℂ (keptDiskMap K a b i) UnitDisk := by
  change DifferentiableOn ℂ (fun z => keptDiskMap K a b i z) UnitDisk
  by_cases hi : i ∈ K
  · simpa [keptDiskMap, hi] using differentiableOn_diskMobius (ha i) (hb i)
  · simp [keptDiskMap, hi]

omit [Fintype ι] in
theorem keptDiskMap_norm_le_one (K : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1) (i : ι) {z : ℂ} (hz : z ∈ UnitDisk) :
    ‖keptDiskMap K a b i z‖ ≤ 1 := by
  by_cases hi : i ∈ K
  · simpa [keptDiskMap, hi] using diskMobius_norm_le_one (ha i) (hb i) ((mem_unitDisk_iff _).1 hz)
  · simpa [keptDiskMap, hi] using (ha i).le

noncomputable def retainedBlaschke (K : Finset ι) (c : ι → ℂ) (z : ℂ) : ℂ :=
  ∏ i ∈ K, blaschkeFactor (c i) z ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem differentiableOn_retainedBlaschke (K : Finset ι) (c : ι → ℂ)
    (hc : ∀ i ∈ K, ‖c i‖ < 1) :
    DifferentiableOn ℂ (retainedBlaschke K c) UnitDisk :=
  DifferentiableOn.finset_prod fun i hi => (differentiableOn_blaschkeFactor (hc i hi)).pow 2

omit [Fintype ι] [DecidableEq ι] in
theorem retainedBlaschke_norm_one (K : Finset ι) (c : ι → ℂ)
    (hc : ∀ i ∈ K, ‖c i‖ < 1) {z : ℂ} (hz : z ∈ UnitCircle) :
    ‖retainedBlaschke K c z‖ = 1 := by
  rw [retainedBlaschke, norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  simp [norm_pow, blaschkeFactor_norm_one (hc i hi) hz]

noncomputable def reversedDiskMap (K : Finset ι) (a b : ι → ℂ) (i : ι) (z : ℂ) : ℂ :=
  let c (j : ι) := conj (a j) * b j
  if i ∈ K then
    ((z * conj (a i) + conj (b i)) / (1 + c i * z)) * ∏ j ∈ K.erase i, blaschkeFactor (c j) z
  else
    conj (a i) * ∏ j ∈ K, blaschkeFactor (c j) z

private theorem c_norm_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    ‖conj a * b‖ < 1 := by
  rw [norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ha

omit [Fintype ι] in
private theorem differentiableOn_reversedDiskMap (K : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1) (i : ι) :
    DifferentiableOn ℂ (reversedDiskMap K a b i) UnitDisk := by
  have hC (j : ι) := c_norm_lt_one (ha j) (hb j)
  change DifferentiableOn ℂ (fun z => reversedDiskMap K a b i z) UnitDisk
  by_cases hi : i ∈ K
  · simp only [reversedDiskMap, if_pos hi]
    refine DifferentiableOn.mul ?_ (DifferentiableOn.finset_prod fun j _ => differentiableOn_blaschkeFactor (hC j))
    apply DifferentiableOn.div
      ((differentiableOn_id.mul (differentiableOn_const _)).add (differentiableOn_const _))
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
    exact fun z hz => one_add_mul_ne_zero (hC i) hz
  · simp only [reversedDiskMap, if_neg hi]
    exact (differentiableOn_const _).mul (DifferentiableOn.finset_prod fun j _ => differentiableOn_blaschkeFactor (hC j))

private theorem diskMap_mul_conj_blaschke {a b z : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1)
    (hz : z ∈ UnitCircle) :
    let c := conj a * b
    diskMobius a b z * conj (blaschkeFactor c z) =
      conj ((z * conj a + conj b) / (1 + c * z)) := by
  let c := conj a * b
  change diskMobius a b z * conj (blaschkeFactor c z) =
    conj ((z * conj a + conj b) / (1 + c * z))
  have hD : 1 + c * z ≠ 0 := one_add_mul_ne_zero_of_mem_unitCircle (c_norm_lt_one ha hb) hz
  have heq : (a + b * z) * conj z = conj (z * conj a + conj b) := by
    rw [map_add, map_mul, conj_conj, conj_conj, add_mul, mul_assoc, mul_conj_eq_one_of_mem_unitCircle hz,
      mul_one, mul_comm a]
  rw [blaschkeFactor_formula, blaschke_numerator _ hz, diskMobius]
  simp only [map_div₀, map_mul, conj_conj]
  change (a+b*z) / (1+c*z) * (conj z * (1+c*z) / conj (1+c*z)) =
    conj (z * conj a + conj b) / conj (1+c*z)
  rw [← heq, div_mul_div_comm, ← mul_assoc, mul_comm (1+c*z), mul_div_mul_right _ _ hD]

omit [Fintype ι] in
private theorem keptDiskMap_mul_conj_prod (K : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1) (i : ι) {z : ℂ} (hz : z ∈ UnitCircle) :
    keptDiskMap K a b i z * conj (∏ j ∈ K, blaschkeFactor (conj (a j) * b j) z) =
      conj (reversedDiskMap K a b i z) := by
  by_cases hi : i ∈ K
  · simp only [keptDiskMap, reversedDiskMap, if_pos hi, map_mul]
    rw [← Finset.mul_prod_erase K (fun j => blaschkeFactor (conj (a j) * b j) z) hi,
      map_mul, ← mul_assoc, diskMap_mul_conj_blaschke (ha i) (hb i) hz]
  · simp only [keptDiskMap, reversedDiskMap, if_neg hi, map_mul, conj_conj]

noncomputable def diskQuadratic (A : ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * (z i * z j)

omit [DecidableEq ι] in
theorem differentiableOn_diskQuadratic {A : ι → ι → ℂ} {g : ι → ℂ → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) UnitDisk) :
    DifferentiableOn ℂ (fun z => diskQuadratic A (fun i => g i z)) UnitDisk :=
  DifferentiableOn.sum (fun i _ =>
    DifferentiableOn.sum fun j _ => (differentiableOn_const _).mul ((hg i).mul (hg j)))

theorem diskQuadratic_orthogonal (K : Finset ι) (A : ι → ι → ℂ) (a b : ι → ℂ) (r : ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G UnitDisk ∧ G 0 = 0 ∧
      ∀ z ∈ UnitCircle,
        (r * diskQuadratic A (fun i => keptDiskMap K a b i z)) *
          conj (z * retainedBlaschke K (fun i => conj (a i) * b i) z) = conj (G z) := by
  let c (i : ι) := conj (a i) * b i
  let G : ℂ → ℂ := fun z => z * conj r * diskQuadratic (fun i j => conj (A i j))
    (fun i => reversedDiskMap K a b i z)
  refine ⟨G, (differentiableOn_id.mul (differentiableOn_const _)).mul
    (differentiableOn_diskQuadratic (differentiableOn_reversedDiskMap K a b ha hb)), by simp [G], ?_⟩
  intro z hz
  let Q := ∏ i ∈ K, blaschkeFactor (c i) z
  have heq : retainedBlaschke K c z = Q * Q := by
    simp [retainedBlaschke, Q, pow_two, Finset.prod_mul_distrib]
  have h := keptDiskMap_mul_conj_prod K a b ha hb
  change (r * diskQuadratic A (fun i => keptDiskMap K a b i z)) *
    conj (z * retainedBlaschke K c z) = conj (G z)
  rw [heq]
  simp only [G, diskQuadratic, map_mul, map_sum, conj_conj]
  have key :
      (∑ i, ∑ j, A i j * (keptDiskMap K a b i z * keptDiskMap K a b j z)) * (conj Q * conj Q) =
        ∑ i, ∑ j, A i j * (conj (reversedDiskMap K a b i z) * conj (reversedDiskMap K a b j z)) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← h i hz, ← h j hz]
    change _ = A i j * (keptDiskMap K a b i z * conj Q * (keptDiskMap K a b j z * conj Q))
    ring
  rw [mul_assoc, mul_left_comm _ (conj z), ← mul_assoc r, key]
  ring

end
end Tridisk
