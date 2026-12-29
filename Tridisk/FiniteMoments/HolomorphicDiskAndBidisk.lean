import Tridisk.FiniteMoments.HolomorphicNormComparison
import Tridisk.Foundations.DiskInequality
import Tridisk.Foundations.BidiskInequality

/-! The von Neumann and Andô inequalities for the holomorphic Taylor calculus. -/

namespace Tridisk.FiniteMoments

theorem holomorphicSchurAglerNorm_eq_scalarNorm_disk (f : HolomorphicPolydisk 1) :
    holomorphicSchurAglerNorm f = holomorphicScalarNorm f :=
  holomorphicNorm_eq_of_polynomialNorm_le f fun p =>
    (schurAglerNorm_eq_polydiskNorm_disk p).le

theorem holomorphicSchurAglerNorm_eq_scalarNorm_bidisk (f : HolomorphicPolydisk 2) :
    holomorphicSchurAglerNorm f = holomorphicScalarNorm f :=
  holomorphicNorm_eq_of_polynomialNorm_le f fun p =>
    (schurAglerNorm_eq_polydiskNorm_bidisk p).le

end Tridisk.FiniteMoments
