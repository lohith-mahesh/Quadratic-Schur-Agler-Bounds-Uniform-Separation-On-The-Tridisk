import Tridisk.UniformQuotient.PolynomialPeaks

/-! # A contractive family of separated peaks

Choose the support neighborhoods inductively close to the common zero at one.
At a new neighborhood earlier peaks are small by continuity. The peak chosen
there has a uniform bound away from its own neighborhood and strong compact decay.
-/

open Complex Filter Metric Set
open scoped Topology

noncomputable section

namespace Tridisk.UniformQuotient

/-- The leakage allocated to a peak. Later leakage totals at most the current allocation. -/
def peakBudget (n : ℕ) : ℝ := (1 / 2) ^ n / 4

theorem peakBudget_pos (n : ℕ) : 0 < peakBudget n := by unfold peakBudget; positivity

theorem peakBudget_le (n : ℕ) : peakBudget n ≤ 1 / 4 := by
  unfold peakBudget
  have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := n)
  linarith

theorem tendsto_peakBudget : Tendsto peakBudget atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / 4) atTop (𝓝 0)
  simpa only [zero_div] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).div_const 4

/-- One polynomial peak with its disk neighborhood, which avoids the common zero. -/
structure LocalizedPeak (n : ℕ) where
  center : ℂ
  radius : ℝ
  cutoffDegree : ℕ
  power : ℕ
  radius_pos : 0 < radius
  center_norm : ‖center‖ = 1
  center_pow : center ^ cutoffDegree = -1
  common_zero_outside : radius < dist (1 : ℂ) center
  power_ge : n ≤ power
  off_neighborhood : ∀ z, ‖z‖ ≤ 1 → radius ≤ dist z center →
    ‖polynomialPeak center cutoffDegree power z‖ ≤ peakBudget n

namespace LocalizedPeak

def neighborhood {n : ℕ} (p : LocalizedPeak n) : Set ℂ := closedBall p.center p.radius

def value {n : ℕ} (p : LocalizedPeak n) : ℂ → ℂ :=
  polynomialPeak p.center p.cutoffDegree p.power

theorem not_mem_one {n : ℕ} (p : LocalizedPeak n) : 1 ∉ p.neighborhood :=
  fun h ↦ (not_le.mpr p.common_zero_outside) (mem_closedBall.mp h)

theorem center_mem {n : ℕ} (p : LocalizedPeak n) : p.center ∈ p.neighborhood :=
  mem_closedBall_self p.radius_pos.le

theorem continuous_value {n : ℕ} (p : LocalizedPeak n) : Continuous p.value :=
  polynomialPeak_continuous _ _ _

@[simp] theorem value_one {n : ℕ} (p : LocalizedPeak n) : p.value 1 = 0 :=
  polynomialPeak_at_accumulation _ _ _

@[simp] theorem value_center {n : ℕ} (p : LocalizedPeak n) : p.value p.center = 1 :=
  polynomialPeak_at_center p.center_norm p.center_pow _

theorem compact_decay {n : ℕ} (p : LocalizedPeak n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖p.value z‖ ≤ ((1 + ‖z‖) / 2) ^ n := by
  refine (polynomialPeak_norm_le_pow p.center_norm hz _ _).trans ?_
  exact pow_le_pow_of_le_one (by positivity) (by linarith) p.power_ge

theorem outside_bound {n : ℕ} (p : LocalizedPeak n) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (ho : z ∉ p.neighborhood) : ‖p.value z‖ ≤ peakBudget n :=
  p.off_neighborhood z hz (le_of_lt (not_le.mp (fun h ↦ ho (mem_closedBall.mpr h))))

end LocalizedPeak

private theorem exists_freshPeak (n : ℕ) (p : (j : Fin n) → LocalizedPeak j) :
    ∃ q : LocalizedPeak n,
      (∀ j : Fin n, Disjoint q.neighborhood (p j).neighborhood) ∧
      ∀ z ∈ q.neighborhood, (∑ j : Fin n, ‖(p j).value z‖) ≤ peakBudget n := by
  let U : Set ℂ := (⋂ j : Fin n, ((p j).neighborhood)ᶜ) ∩
    {z | (∑ j : Fin n, ‖(p j).value z‖) < peakBudget n}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite (fun j ↦ isClosed_closedBall.isOpen_compl)
    · exact isOpen_lt (continuous_finset_sum _ (fun j _ ↦ (p j).continuous_value.norm))
        continuous_const
  have h1 : (1 : ℂ) ∈ U := by
    refine ⟨mem_iInter.mpr (fun j ↦ (p j).not_mem_one), ?_⟩
    change (∑ j : Fin n, ‖(p j).value 1‖) < peakBudget n
    simpa only [LocalizedPeak.value_one, norm_zero, Finset.sum_const_zero] using peakBudget_pos n
  obtain ⟨j, hj⟩ := (tendsto_peakCenter.eventually (hU.mem_nhds h1)).exists
  let ζ := peakCenter j
  have hζ : ζ ∈ U := hj
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζ)
  let r := min (r₀ / 2) (dist (1 : ℂ) ζ / 2)
  have hd : 0 < dist (1 : ℂ) ζ := dist_pos.mpr (peakCenter_ne_one j).symm
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hd)
  obtain ⟨k, hkn, hk⟩ := exists_polynomialPeak_small_off (peakCenter_norm j)
    (j + 1) hr (peakBudget_pos n) n
  let q : LocalizedPeak n :=
    ⟨ζ, r, j + 1, k, hr, peakCenter_norm j, peakCenter_pow j,
      (min_le_right _ _).trans_lt (half_lt_self hd), hkn, hk⟩
  have hq : q.neighborhood ⊆ U := by
    intro z hz
    apply hsub
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt <|
      (min_le_left _ _).trans_lt (half_lt_self hr₀))
  refine ⟨q, fun j ↦ Set.disjoint_left.mpr (fun z hz ↦ ?_), fun z hz ↦ ((hq hz).2).le⟩
  exact mem_iInter.mp ((hq hz).1) j

/-- Sequentially choose neighborhoods close enough to one to suppress all earlier peaks. -/
def separatedPeak (n : ℕ) : LocalizedPeak n :=
  Classical.choose (exists_freshPeak n (fun j ↦ separatedPeak j.val))
termination_by n
decreasing_by all_goals exact j.isLt

theorem separatedPeak_disjoint {j n : ℕ} (hjn : j < n) :
    Disjoint (separatedPeak n).neighborhood (separatedPeak j).neighborhood := by
  conv_lhs => rw [separatedPeak]
  exact (Classical.choose_spec (exists_freshPeak n (fun j ↦ separatedPeak j.val))).1 ⟨j, hjn⟩

theorem separatedPeak_earlier (n : ℕ) {z : ℂ} (hz : z ∈ (separatedPeak n).neighborhood) :
    (∑ j : Fin n, ‖(separatedPeak j).value z‖) ≤ peakBudget n := by
  nth_rw 1 [separatedPeak] at hz
  exact (Classical.choose_spec (exists_freshPeak n (fun j ↦ separatedPeak j.val))).2 z hz

end Tridisk.UniformQuotient

