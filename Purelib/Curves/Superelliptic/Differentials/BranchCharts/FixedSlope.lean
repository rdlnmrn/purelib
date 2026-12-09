module

import Purelib.Curves.Superelliptic.Charts.Branch.Cap.PowerBound
public import Purelib.Curves.Superelliptic.Charts.Branch.Cap
public import Purelib.Curves.Superelliptic.Charts.Branch.Inverse
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # A fixed-slope density domain on the original branch cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (FixedSlopeAnchor Sample)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

set_option genInjectivity false in
/-- The original cap center and one spatial refinement paid by its fixed-slope inverse anchor.

The refinement retains the same center cache, coefficient and neighborhood
owner. Its complete box and its sheet powers fit within the actual budget
of the retained anchor on that same center.
-/
public structure FixedSlopeSupport (source : Cap original index) (higher : 1 < curve.polynomial.natDegree) where
  /-- The prepared inverse anchor on the saved center of the source cap. -/
  anchor : FixedSlopeAnchor (source.center.coordinate.zeroTarget higher)
  /-- The chosen spatial refinement with both original box bounds. -/
  spatial : (radius : Rational) ×
    {refined : source.Refinement radius //
      refined.val.box.normSqBound ≤ anchor.targetBudget ∧ refined.val.box.normSqBound ^ sheets ≤ anchor.targetBudget}

/-- Select the domain of the fixed-slope branch density on the actual source cap.

The original zero-target center supplies the anchor and its positive
budget. One spatial refinement prepares the new corners from the same
owner and retains the source center and coefficient.
-/
public def prepareFixedSlopeSupport (source : Cap original index) (higher : 1 < curve.polynomial.natDegree) :
    FixedSlopeSupport source higher :=
  let anchor := FixedSlopeAnchor.prepare (source.center.coordinate.zeroTarget higher)
  let spatial := source.refineForSpatialBound anchor.targetBudget anchor.targetBudget_positive
  ⟨anchor, spatial⟩

namespace FixedSlopeSupport

variable {source : Cap original index} {higher : 1 < curve.polynomial.natDegree}

/-- Read the actual stored spatial refinement of the original cap. -/
@[expose] public def cap (support : FixedSlopeSupport source higher) : Cap original index := support.spatial.2.val.val

/-- The same computed cap bounds every actual parameter's sheet-power target. -/
public theorem target_paid (support : FixedSlopeSupport source higher) {parameter : Canonical}
    (inside : support.cap.box.Contains parameter) : normSq (parameter ^ sheets) ≤ support.anchor.targetBudget :=
  (normSq_pow parameter sheets).trans_le
    ((Arithmetic.pow_le_pow_direct (normSq_nonneg _) (Box.normSq_le_normSqBound inside) sheets).trans
      support.spatial.2.property.2)

/-- The finite density model approximates the original paid coefficient sampled on this refined cap.

The original coordinate is transported only across the retained
neighborhood equality. Cap membership pays the powered target, while
the independently chosen inverse stage pays its own residual.
-/
public theorem density_error_le (support : FixedSlopeSupport source higher)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {parameter : Canonical} (parameterInside : support.cap.box.Contains parameter)
    {inside : (support.cap.neighborhoods.box index).Contains parameter}
    (coordinate : Coordinate support.cap.neighborhoods index parameter inside)
    (inverseDepth reciprocalDepth stage : Nat) (paid : quarterRadius 1 stage ≤ support.anchor.targetBudget) :
    normSq ((rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive
        inverseDepth reciprocalDepth).eval parameter -
      (sheets : Canonical) * ((curve.clearedPolynomial coefficients rows
        (coordinate.paidReading stage)).eval parameter /
        (GCD.derivative curve.polynomial).eval (coordinate.paidReading stage))) ≤
      rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth stage := by
  let same := support.cap.neighborhoods_eq.trans source.neighborhoods_eq.symm
  let originalCoordinate := coordinate.castNeighborhoods same
  let reading := Sample.ofCoordinate (neighborhood := source.neighborhoods.inverseNeighborhood higher index)
    (originalCoordinate.inverseCoordinate higher) stage
  have paidRead : reading.reading = coordinate.paidReading stage :=
    (originalCoordinate.inverseSample_reading higher stage).trans
      (coordinate.castNeighborhoods_paidReading same stage)
  have error := rows.polynomialDensity_error_le support.anchor source.neighborhoods.sheetsPositive support.cap.box
    parameterInside inverseDepth reciprocalDepth reading (support.target_paid parameterInside) paid
  rw [paidRead] at error
  exact error

end FixedSlopeSupport

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap
