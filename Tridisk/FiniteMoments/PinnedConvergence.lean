import Tridisk.FiniteMoments.PinnedSqueeze
import Tridisk.FiniteMoments.PinnedLimits

/-! The quadratic upper tests converge uniformly on the scalar unit sphere. -/

namespace Tridisk.FiniteMoments

open Filter
open scoped ENNReal

theorem pinnedMoment_relative_error {d N : ℕ} (hN : 3 ≤ N) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) :
    0 ≤ (pinnedNorm N p).toReal - (schurAglerNorm p).toReal ∧
    (pinnedNorm N p).toReal - (schurAglerNorm p).toReal ≤
      (Real.pi / N)^2 * (schurAglerNorm p).toReal :=
  pinnedError_of_squeeze hN p hp (by
    simpa only [one_div] using (pinnedMoment_squeeze hN p hp).2.2)

theorem pinnedMoment_uniform_error {d N : ℕ} (hN : 3 ≤ N) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) (hn : torusNorm p = 1) :
    |(pinnedNorm N p).toReal - (schurAglerNorm p).toReal| ≤
      (3 : ℝ)^d * (Real.pi / N)^2 :=
  pinnedUniformError_of_squeeze hN p hp hn (by
    simpa only [one_div] using (pinnedMoment_squeeze hN p hp).2.2)

theorem pinnedMoment_tendstoUniformlyOn (d : ℕ) :
    TendstoUniformlyOn (fun N (p : Polynomial d) => (pinnedNorm N p).toReal)
      (fun p => (schurAglerNorm p).toReal) atTop
      {p | p.totalDegree ≤ 2 ∧ torusNorm p = 1} :=
  pinnedUniformTendsto_of_squeeze fun _ hN p hp => by
    simpa only [one_div] using (pinnedMoment_squeeze hN p hp).2.2

end Tridisk.FiniteMoments
