import Tridisk.Certificates.PinnedSliceReplayHeaders

/-! Check the structural adjacency and witness references once per stripe.
The geometric checks are separate from numerical witness soundness. -/

namespace Tridisk.Certificates

/-- Check all initial rectangles in a stripe after its single decoding. -/
def pinnedSliceReplayStripeCheck (i : Fin 190) : Bool :=
  match pinnedSliceReplayStripe i with
  | none => false
  | some roots =>
    (List.finRange 25).all fun j =>
      (roots[j.val]?.getD (.empty (1/4))).check (11899/50000)
        replayCapCheck replayLeafCheck (pinnedSliceRootRectangle i j)

attribute [local irreducible] pinnedSliceReplayStripe replayCapCheck replayLeafCheck

set_option maxRecDepth 10000 in
theorem pinnedSliceReplayRoot_checked_of_stripe (i : Fin 190)
    (h : pinnedSliceReplayStripeCheck i = true) (j : Fin 25) :
    (pinnedSliceReplayRoot i j).check (11899/50000) replayCapCheck replayLeafCheck
      (pinnedSliceRootRectangle i j) = true := by
  unfold pinnedSliceReplayStripeCheck at h
  cases hs : pinnedSliceReplayStripe i with
  | none =>
    rw [hs] at h
    contradiction
  | some roots =>
    rw [hs] at h
    change (List.finRange 25).all (fun k =>
      (roots[k.val]?.getD (.empty (1/4))).check (11899/50000)
        replayCapCheck replayLeafCheck (pinnedSliceRootRectangle i k)) = true at h
    have hj := List.all_eq_true.mp h j (List.mem_finRange j)
    unfold pinnedSliceReplayRoot
    rw [hs]
    exact hj

/-- A short block keeps the kernel's concrete stripe reductions bounded. -/
def pinnedSliceReplayBlockCheck (b : Fin 38) : Bool :=
  (List.finRange 5).all fun j =>
    pinnedSliceReplayStripeCheck ⟨b.val*5+j.val, by omega⟩

attribute [local irreducible] pinnedSliceReplayStripeCheck

set_option maxRecDepth 10000 in
theorem pinnedSliceReplayRoot_checked_of_blocks
    (h : ∀ b : Fin 38, pinnedSliceReplayBlockCheck b = true)
    (i : Fin 190) (j : Fin 25) :
    (pinnedSliceReplayRoot i j).check (11899/50000) replayCapCheck replayLeafCheck
      (pinnedSliceRootRectangle i j) = true := by
  apply pinnedSliceReplayRoot_checked_of_stripe i _ j
  let b : Fin 38 := ⟨i.val/5, by omega⟩
  let t : Fin 5 := ⟨i.val%5, by omega⟩
  let w : Fin 190 := ⟨b.val*5+t.val, by omega⟩
  have hw : w = i := Fin.ext (by dsimp [w,b,t]; omega)
  have hb := h b
  unfold pinnedSliceReplayBlockCheck at hb
  have ht : pinnedSliceReplayStripeCheck w = true :=
    List.all_eq_true.mp hb t (List.mem_finRange t)
  exact hw ▸ ht

end Tridisk.Certificates
