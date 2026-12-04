module

public import Purelib.Curves.Hyperelliptic.Preparation.Path
public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Uniform

/-! # Regular path preparation with clearance of the original coordinate pairs

Each original coefficient bound contributes its own exact affine
coordinate tables. Clearance of those pairs pays the same finite covers.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense

namespace Prepared

variable {family : Bivariate.Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds}

/-- Pay the original finite covers from clearance of both exact retained coordinate pairs.

Each certificate is indexed by the displayed coefficients on the same
oriented interval. Both original coarse datasets are consumed to prepare
the regular result.
-/
def withCoordinateClearance (data : Prepared family origin direction interval)
    (leading : Clearance.Pair.Basic.Certificate data.leading.realPolynomial data.leading.imagPolynomial interval)
    (resultant : Clearance.Pair.Basic.Certificate
      data.resultant.realPolynomial data.resultant.imagPolynomial interval) :
    {result : Prepared family origin direction interval // result.Regular} :=
  let first := data.leading.withCoordinateClearance leading
  let last := data.resultant.withCoordinateClearance resultant
  ⟨⟨first.val, last.val⟩, ⟨first.property, last.property⟩⟩

end Prepared

end Purelib.Curves.Hyperelliptic.Preparation.Path

end
