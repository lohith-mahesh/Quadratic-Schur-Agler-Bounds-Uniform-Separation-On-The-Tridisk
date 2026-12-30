import Tridisk.UniformQuotient.SelectedCoefficients
import Tridisk.UniformQuotient.RaySeries

/-! Exact selected coefficients for the three-level tree. -/

namespace Tridisk.Ray

open scoped BigOperators

noncomputable section

private theorem fold_supported_subset {n : ℕ} {r σ : ℝ} (l : List (SupportedSeries n))
    {S T : Set (Leaf n)} (ab : TermSeries n × TermSeries n)
    (hST : S ⊆ T) (hPair : l.Pairwise childDisjoint) (hDisj : ∀ f ∈ l, Disjoint S f.1)
    (h₀ : supportedTerms S ab.1) (h₁ : supportedTerms S ab.2)
    (hSup : ∀ f ∈ l, supportedTerms f.1 f.2)
    (hSub : ∀ f ∈ l, f.1 ⊆ T) :
    supportedTerms T ((l.map Prod.snd).foldl (termRow r σ) ab).2 := by
  induction l generalizing S ab with
  | nil => exact supportedTerms_mono hST h₁
  | cons f fs ih =>
      obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hPair
      have hF := hSup f (by simp)
      have hS := hSub f (by simp)
      have hd := hDisj f (by simp)
      have hs := termRow_supported hd h₀ h₁ hF r σ
      have h' (g : SupportedSeries n) (hg : g ∈ fs) : Disjoint (S ∪ f.1) g.1 :=
        Set.disjoint_union_left.mpr ⟨hDisj g (by simp [hg]), hNext g hg⟩
      rw [List.map_cons, List.foldl_cons]
      exact ih _ (Set.union_subset hST hS) hTail h' hs.1 hs.2
        (fun g hg => hSup g (by simp [hg])) (fun g hg => hSub g (by simp [hg]))

theorem combine_supported_subset {n k : ℕ} (r σ : ℝ) (f : Fin k → SupportedSeries n)
    (T : Set (Leaf n)) (hDisj : Pairwise fun i j => Disjoint (f i).1 (f j).1)
    (hSup : ∀ i, supportedTerms (f i).1 (f i).2)
    (hSub : ∀ i, (f i).1 ⊆ T) :
    supportedTerms T (combineChildren r σ (List.ofFn fun i => (f i).2)) := by
  have h₀ : supportedTerms ∅ (initialTerms n).1 := by
    intro t ht
    obtain rfl : t = ⟨1,0⟩ := by simpa [initialTerms] using ht
    exact ⟨fun _ _ => rfl, fun _ => by simp⟩
  have h₁ : supportedTerms ∅ (initialTerms n).2 := by simp [initialTerms, supportedTerms]
  rw [show (List.ofFn fun i => (f i).2) = (List.ofFn f).map Prod.snd by simp [Function.comp_def]]
  refine fold_supported_subset (List.ofFn f) _ (Set.empty_subset T) ?_ ?_ h₀ h₁ ?_ ?_
  · exact (List.pairwise_ofFn (R:=childDisjoint) (f:=f)).mpr (fun i j h => hDisj h.ne)
  · simp
  · intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact hSup i
  · intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact hSub i

theorem combine_coeff_at_child {n k : ℕ} {r σ : ℝ} (hr : 0 < r)
    (f : Fin k → SupportedSeries n) (s : Leaf n) (i : Fin k)
    (hDisj : Pairwise fun i j => Disjoint (f i).1 (f j).1)
    (hSup : ∀ i, supportedTerms (f i).1 (f i).2)
    (hMass : ∀ i, termBetween (massProjection n) 1 1 (f i).2)
    (hSel : s ∈ (f i).1) :
    labelledCoeff (combineChildren r σ (List.ofFn fun j => (f j).2)) (leafUnit s) =
      ((σ : ℂ) * (r : ℂ) ^ (k - 1)) * labelledCoeff (f i).2 (leafUnit s) := by
  let l := List.ofFn f
  have hLen : l.length = k := by simp [l]
  have hkp : 0 < l.length := by rw [hLen]; exact Nat.zero_lt_of_lt i.isLt
  have hPair : l.Pairwise childDisjoint :=
    (List.pairwise_ofFn (R:=childDisjoint) (f:=f)).mpr (fun j j' hj => hDisj (ne_of_lt hj))
  have hSu : ∀ g ∈ l, supportedTerms g.1 g.2 := by
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact hSup j
  have hMa : ∀ g ∈ l, termBetween (massProjection n) 1 1 g.2 := by
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact hMass j
  have h := combine_selected_coeff (σ:=σ) hr l hkp s hPair hSu hMa
  simp only [l, List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn] at h
  rw [h, Finset.sum_eq_single i]
  · intro j _ hji
    exact labelledCoeff_zero_of_unsupported (hSup j)
      (leafUnit_not_supported (Set.disjoint_left.mp (hDisj hji.symm) hSel))
  · simp

def leafSupport {n : ℕ} (s : Leaf n) : SupportedSeries n := ({s}, leafSeries s)

def leafChildrenSupport {n : ℕ} (a b : Fin n) : SupportedSeries n :=
  ({s | s.1 = a ∧ s.2.1 = b}, leafChildren a b)

def branchChildrenSupport {n : ℕ} (a : Fin n) : SupportedSeries n :=
  ({s | s.1 = a}, branchChildren a)

theorem leafSupport_supported {n : ℕ} (s : Leaf n) :
    supportedTerms (leafSupport s).1 (leafSupport s).2 := by
  intro t ht
  have h : t = ⟨1, leafUnit s⟩ := by simpa [leafSupport, leafSeries] using ht
  subst t
  exact ⟨leafUnit_supported (by simp [leafSupport]), fun z => by
    by_cases h : z = s <;> simp [leafUnit, h]⟩

private theorem disjoint_leafSupport {n : ℕ} (a b : Fin n) :
    Pairwise fun i j => Disjoint (leafSupport (a,b,i)).1 (leafSupport (a,b,j)).1 := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro s hs ht
  simp only [leafSupport, Set.mem_singleton_iff] at hs ht
  exact hij (congrArg (fun t : Leaf n => t.2.2) (hs.symm.trans ht))

private theorem disjoint_leafChildrenSupport {n : ℕ} (a : Fin n) :
    Pairwise fun i j => Disjoint (leafChildrenSupport a i).1 (leafChildrenSupport a j).1 := by
  intro i j hij
  exact Set.disjoint_left.mpr (fun _ hs ht => hij (hs.2.symm.trans ht.2))

private theorem disjoint_branchChildrenSupport {n : ℕ} :
    Pairwise fun i j : Fin n => Disjoint (branchChildrenSupport i).1 (branchChildrenSupport j).1 := by
  intro i j hij
  exact Set.disjoint_left.mpr (fun _ hs ht => hij (hs.symm.trans ht))

theorem leafChildren_supported {n : ℕ} (a b : Fin n) :
    supportedTerms (leafChildrenSupport a b).1 (leafChildrenSupport a b).2 := by
  change supportedTerms (leafChildrenSupport a b).1 (leafChildren a b)
  unfold leafChildren
  exact combine_supported_subset (rho n) (sigma n) (fun i => leafSupport (a,b,i))
    _ (disjoint_leafSupport a b) (fun i => leafSupport_supported (a,b,i)) (by
      intro i s hs
      simp only [leafSupport, Set.mem_singleton_iff] at hs
      subst s
      exact ⟨rfl,rfl⟩)

theorem branchChildren_supported {n : ℕ} (a : Fin n) :
    supportedTerms (branchChildrenSupport a).1 (branchChildrenSupport a).2 := by
  change supportedTerms (branchChildrenSupport a).1 (branchChildren a)
  unfold branchChildren
  exact combine_supported_subset (rho n) (sigma n) (leafChildrenSupport a) _
    (disjoint_leafChildrenSupport a) (leafChildren_supported a) (fun _ _ hs => hs.1)

theorem raySeries_supported {n : ℕ} : supportedTerms Set.univ (raySeries n) := by
  unfold raySeries
  exact combine_supported_subset (rho n) (sigma n) branchChildrenSupport _
    disjoint_branchChildrenSupport branchChildren_supported (fun _ _ _ => Set.mem_univ _)

theorem labelledCoeff_raySeries {n : ℕ} (hn : 2 ≤ n) (s : Leaf n) :
    labelledCoeff (raySeries n) (leafUnit s) = (((sigma n * rho n ^ (n - 1)) ^ 3 : ℝ) : ℂ) := by
  have hρ := rho_pos hn
  have leafChildMass (a b : Fin n) : termBetween (massProjection n) 1 1 (leafChildren a b) := by
    unfold leafChildren
    apply combineChildren_mass
    intro f hf
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hf
    exact leafSeries_mass (a,b,c)
  have branchMass (a : Fin n) : termBetween (massProjection n) 1 1 (branchChildren a) := by
    unfold branchChildren
    apply combineChildren_mass
    intro f hf
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
    exact leafChildMass a b
  have h₁ := combine_coeff_at_child (σ:=sigma n) hρ branchChildrenSupport s s.1 disjoint_branchChildrenSupport
    branchChildren_supported branchMass rfl
  change labelledCoeff (raySeries n) (leafUnit s) = _ at h₁
  rw [h₁]
  simp only [branchChildrenSupport]
  have h₂ := combine_coeff_at_child (σ:=sigma n) hρ (leafChildrenSupport s.1) s s.2.1 (disjoint_leafChildrenSupport s.1)
    (leafChildren_supported s.1) (leafChildMass s.1) ⟨rfl,rfl⟩
  change labelledCoeff (branchChildren s.1) (leafUnit s) = _ at h₂
  rw [h₂]
  simp only [leafChildrenSupport]
  have h₃ := combine_coeff_at_child (σ:=sigma n) hρ (fun i => leafSupport (s.1,s.2.1,i)) s s.2.2
    (disjoint_leafSupport s.1 s.2.1) (fun i => leafSupport_supported (s.1,s.2.1,i))
    (fun i => leafSeries_mass (s.1,s.2.1,i)) (by simp [leafSupport])
  change labelledCoeff (leafChildren s.1 s.2.1) (leafUnit s) = _ at h₃
  rw [h₃]
  simp [leafSupport, leafSeries, labelledCoeff]
  ring

end

end Tridisk.Ray

