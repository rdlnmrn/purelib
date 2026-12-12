module

public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Approximation.Matrix
import Purelib.Data.Gaussian.Norm.Basic

/-! The canonical inverse floor of an empty named period matrix. -/

public section

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScalarCandidateLowerCertificate

open Purelib.Data.Gaussian

/-- The original synchronized inverse scalar has squared-norm floor one in dimension zero.

Only the size proof is eliminated. The certificate still belongs to the
supplied named matrix and its canonical fraction-free inverse.
-/
@[expose] def ofEmpty {size : Nat} (matrix : NamedMatrix size) (empty : size = 0) :
    ScalarCandidateLowerCertificate matrix where
  lowerSq := 1
  positive := by decide
  sample_lower := by
    cases empty
    intro index
    change (1 : Coordinate) ≤ Norm.Basic.normSq 1
    rw [Norm.Basic.normSq_one]

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScalarCandidateLowerCertificate
