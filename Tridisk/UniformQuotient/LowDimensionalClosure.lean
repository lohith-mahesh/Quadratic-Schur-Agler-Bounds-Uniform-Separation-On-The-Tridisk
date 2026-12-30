import Tridisk.UniformQuotient.BoundedHolomorphic
import Tridisk.FiniteMoments.HolomorphicDiskAndBidisk

/-! The disk and bidisk cases of uniform quotient separation. -/

open scoped ENNReal

namespace Tridisk.UniformQuotient

open FiniteMoments

/-- The disk has trivial uniform quotient by the finite-Schur–Agler-norm class. -/
theorem uniformSAClosure_disk : uniformSAClosure 1 = ⊤ := by
  apply top_unique
  intro f _
  apply (finiteSchurAgler 1).le_topologicalClosure
  rw [mem_finiteSchurAgler_iff, holomorphicSchurAglerNorm_eq_scalarNorm_disk]
  exact f.scalarNorm_le.trans_lt ENNReal.ofReal_lt_top

/-- The bidisk has trivial uniform quotient by the finite-Schur–Agler-norm class. -/
theorem uniformSAClosure_bidisk : uniformSAClosure 2 = ⊤ := by
  apply top_unique
  intro f _
  apply (finiteSchurAgler 2).le_topologicalClosure
  rw [mem_finiteSchurAgler_iff, holomorphicSchurAglerNorm_eq_scalarNorm_bidisk]
  exact f.scalarNorm_le.trans_lt ENNReal.ofReal_lt_top

end Tridisk.UniformQuotient
