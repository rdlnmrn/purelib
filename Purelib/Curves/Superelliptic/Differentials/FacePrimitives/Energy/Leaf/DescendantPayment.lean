module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Riemann.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.SpatialPayment

/-! # Prepare the paid leaf's actual spatial and coefficient requests before building its descendants -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (Coordinates)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates (FaceIndex QueryAt)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt (BoundaryPreparation)
open Purelib.Riemann.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint (prepareSpatialPayment)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {ambient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {outer inner : Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {anchor : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start stage : Nat} {retained : BoundaryPreparation anchor current start}
  {localBox : Box} {center reading : Canonical} {radius epsilon : Rational}

namespace LeafTriangle

/-- The spatial and reciprocal requests indexed by the unchanged coefficient, boxes and paid scalars. -/
@[expose] public def DescendantPayment (polynomial : CoefficientPolynomial) (whole leaf : Box)
    (reading : Canonical) (epsilon bound : Rational) : Type :=
  (_space : Selection (denseLipschitzBound polynomial whole * leaf.diagonalSq) 0 (normSq reading / 384)) ×
    {tolerance : Rational // tolerance = leafTolerance (epsilon ^ 2 / 2) bound ∧ 0 < tolerance}

set_option cleanup.letToHave false in
/-- Prepare the original positive child's two requests without changing its geometry or saved reading.

The spatial request uses its own original native leaf diagonal and its
exact coarse primitive. The reciprocal request is the same canonical
whole-leaf tolerance already required of that coarse primitive.
-/
public def prepareDescendantPayment (mixed : rows.BoundaryPrimitive retained stage)
    (paid : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (_saved : LeafTriangle mixed.primitive localBox center radius epsilon reading)
    (readingPositive : 0 < normSq reading) (epsilonPositive : 0 < epsilon) :
    DescendantPayment mixed.polynomial retained.aligned.domain.2.val (coordinates.leaf mesh position.1).1.val
      reading epsilon paid.2.2.val := by
  let whole := retained.aligned.domain.2.val
  let leaf := (coordinates.leaf mesh position.1).1.val
  let space := prepareSpatialPayment mixed.polynomial whole leaf reading readingPositive
  let tolerance := leafTolerance (epsilon ^ 2 / 2) paid.2.2.val
  have targetPositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  exact ⟨space, tolerance, rfl, leafTolerance_positive targetPositive paid.2.2.property.2⟩

namespace DescendantPayment

variable {polynomial : CoefficientPolynomial} {whole leaf : Box} {bound : Rational}

/-- The same pre-mesh spatial request lifts to an absolute native mesh depth. -/
@[expose] public def depth (request : DescendantPayment polynomial whole leaf reading epsilon bound)
    (coarseDepth : Nat) : Nat :=
  coarseDepth + request.1.stage

/-- An actual later dyadic descendant depth pays the same original spatial selection. -/
public theorem ready (request : DescendantPayment polynomial whole leaf reading epsilon bound)
    {coarseDepth fineDepth extra : Nat}
    (depthRead : fineDepth = coarseDepth + extra) (later : request.depth coarseDepth ≤ fineDepth) :
    request.1.stage ≤ extra :=
  Nat.le_of_add_le_add_left (later.trans_eq depthRead)

end DescendantPayment
end LeafTriangle
end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive
