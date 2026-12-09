module

import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedRestoration
import Purelib.Riemann.Normalization.InverseRootPolynomial

/-! Scalar comparison scales for concatenated prepared and restored chart polygons. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedConcatenation.Samples

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedRestoration.BasisCommonParentRequest.Plan
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds (BasisBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse (UniformBounds)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate)
open Acquisition.Sample

public section

variable {genus : Nat} {curve : HyperellipticCurve genus}
  {collar : ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap}
  {bounds : UniformBounds regular.padded}
  {basis : BasisBounds bounds}
  {allowance : Coordinate}

/-- Both internal errors and the complete polygon of parent totals are paid. The count is the original parent count, not
a refinement-dependent mesh size. -/
@[expose] def concatenationScale (count : Nat) : Coordinate :=
  2 * ((count : Coordinate) ^ 2 * (82 * (4 * allowance) ^ 2) +
    16 * (count : Coordinate) ^ 4 * (4 * allowance) ^ 2 * PreparedComparison.restoredTotalBound
      (basis := basis) (allowance := allowance))

/-- The extra starting-value ribbon is controlled by the initial direct endpoint, independently of the number of
acquired chart intervals. -/
@[expose] def traceComparisonScale (count : Nat) : Coordinate :=
  2 * (concatenationScale (basis := basis) (allowance := allowance) count +
    4 * (2 + 8 * basis.coefficient) * (count : Coordinate) ^ 2 * (4 * allowance) ^ 2)

end
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedConcatenation.Samples
