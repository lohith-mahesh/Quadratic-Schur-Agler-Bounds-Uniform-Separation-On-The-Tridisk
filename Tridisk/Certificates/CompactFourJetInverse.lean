import Mathlib.Tactic.FinCases
import Tridisk.Certificates.CompactFourJetBlock0
import Tridisk.Certificates.CompactFourJetBlock1
import Tridisk.Certificates.CompactFourJetBlock2
import Tridisk.Certificates.CompactFourJetBlock3

/-! Soundness of the four small natural-residue checks. -/

namespace Tridisk.Certificates.CompactFourJet

open scoped BigOperators

private theorem packRow_recovers (i : Fin 20) (h : i.val / 5 < 4) :
    packRow ⟨i.val / 5,h⟩ ⟨i.val % 5,Nat.mod_lt _ (by decide)⟩ = i := by
  ext
  change (5 * (i.val / 5) + i.val % 5) % 20 = i.val
  rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]

theorem certifiedInverse : A * B = 1 := by
  have blocks (i : Fin 4) : checkBlock i = true := by
    fin_cases i
    · exact compactBlockAccepted0
    · exact compactBlockAccepted1
    · exact compactBlockAccepted2
    · exact compactBlockAccepted3
  ext i k
  have hi : i.val / 5 < 4 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).2 i.isLt
  let v : Fin 4 := ⟨i.val / 5, hi⟩
  let j : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  have hb := blocks v
  unfold checkBlock at hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp hb j (List.mem_finRange j)) k (List.mem_finRange k)
  have he : packRow v j = i := packRow_recovers i hi
  change decide (dot (packRow v j) k % 103 = if packRow v j = k then 1 else 0) = true at h
  rw [he] at h
  have h' : dot i k % 103 = if i = k then 1 else 0 := of_decide_eq_true h
  have hc : ((dot i k % 103 : ℕ) : ZMod 103) =
      ((if i = k then 1 else 0 : ℕ) : ZMod 103) := congrArg (fun n : ℕ => (n : ZMod 103)) h'
  rw [ZMod.natCast_mod] at hc
  by_cases hik : i = k <;>
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, dot, finRange_sum, Nat.cast_sum,
      Nat.cast_mul, hik] using hc

end Tridisk.Certificates.CompactFourJet
