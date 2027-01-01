import Mathlib.Tactic

/-! Kernel checks can be split into small contiguous blocks without
weakening coverage of the finite table. -/

namespace Tridisk.Certificates

def pinnedSliceReplayCheckBlock (f : ℕ → Bool) (start size : ℕ) : Bool :=
  (List.range size).all (fun j => f (start+j))

theorem pinnedSliceReplayCheckBlock_sound {f : ℕ → Bool} {start size i : ℕ}
    (hc : pinnedSliceReplayCheckBlock f start size = true)
    (hlo : start ≤ i) (hhi : i < start+size) : f i = true := by
  have hj : i-start ∈ List.range size := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp hc _ hj
  rwa [show start+(i-start)=i by omega] at hh

/-- Combine successful equal-size blocks into a single checked range. -/
theorem pinnedSliceReplayCheckBlocks_sound (f : ℕ → Bool) (size count : ℕ) (hs : 0 < size)
    (h : ∀ j : Fin count, pinnedSliceReplayCheckBlock f (size*j.val) size = true)
    (i : ℕ) (hi : i < size*count) : f i = true := by
  have hc : i/size < count := (Nat.div_lt_iff_lt_mul hs).2 (by simpa [mul_comm] using hi)
  have hd := Nat.div_add_mod i size
  have hr := Nat.mod_lt i hs
  apply pinnedSliceReplayCheckBlock_sound (h ⟨i/size,hc⟩)
  · change size*(i/size) ≤ i
    omega
  · change i < size*(i/size)+size
    omega

end Tridisk.Certificates
