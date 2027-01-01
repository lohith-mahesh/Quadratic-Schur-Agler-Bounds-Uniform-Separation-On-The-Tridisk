import Tridisk.Certificates.PinnedSliceReplayCheck00
import Tridisk.Certificates.PinnedSliceReplayCheck01
import Tridisk.Certificates.PinnedSliceReplayCheck02
import Tridisk.Certificates.PinnedSliceReplayCheck03
import Tridisk.Certificates.PinnedSliceReplayCheck04

/-! Exact compatibility of every root rectangle with the independently
indexed radial and polygon headers. -/

namespace Tridisk.Certificates

attribute [local irreducible] pinnedSliceReplayBlockCheck

private theorem pinnedSliceReplayBlocks_checked (b : Fin 38) :
    pinnedSliceReplayBlockCheck b = true := by
  have hb := b.isLt
  by_cases h0 : b.val < 8
  · let k : Fin 8 := ⟨b.val-0, by omega⟩
    have he : (⟨0+k.val, by omega⟩ : Fin 38) = b := Fin.ext (by dsimp [k]; omega)
    exact he ▸ pinnedSliceReplayBlocks00_checked k
  by_cases h1 : b.val < 16
  · let k : Fin 8 := ⟨b.val-8, by omega⟩
    have he : (⟨8+k.val, by omega⟩ : Fin 38) = b := Fin.ext (by dsimp [k]; omega)
    exact he ▸ pinnedSliceReplayBlocks01_checked k
  by_cases h2 : b.val < 24
  · let k : Fin 8 := ⟨b.val-16, by omega⟩
    have he : (⟨16+k.val, by omega⟩ : Fin 38) = b := Fin.ext (by dsimp [k]; omega)
    exact he ▸ pinnedSliceReplayBlocks02_checked k
  by_cases h3 : b.val < 32
  · let k : Fin 8 := ⟨b.val-24, by omega⟩
    have he : (⟨24+k.val, by omega⟩ : Fin 38) = b := Fin.ext (by dsimp [k]; omega)
    exact he ▸ pinnedSliceReplayBlocks03_checked k
  let k : Fin 6 := ⟨b.val-32, by omega⟩
  have he : (⟨32+k.val, by omega⟩ : Fin 38) = b := Fin.ext (by dsimp [k]; omega)
  exact he ▸ pinnedSliceReplayBlocks04_checked k

/-- All 4,750 initial rectangles have a structurally valid replay tree. -/
theorem pinnedSliceReplayRoot_checked (i : Fin 190) (j : Fin 25) :
    (pinnedSliceReplayRoot i j).check (11899/50000) replayCapCheck replayLeafCheck
      (pinnedSliceRootRectangle i j) = true :=
  pinnedSliceReplayRoot_checked_of_blocks pinnedSliceReplayBlocks_checked i j

end Tridisk.Certificates
