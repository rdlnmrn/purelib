module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.AffineDensity
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.ModelPayment
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.SpatialPayment
import Purelib.Geometry.Rational.Box.Gaussian.Corners

/-! # Pay the actual spatial and reciprocal margins from the original pre-mesh requests -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive
namespace LeafTriangle.DescendantPayment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetBox spatial_coefficient_gap_le)

variable {polynomial : CoefficientPolynomial} {whole leaf localBox : Box}
  {center reading : Canonical} {radius epsilon bound : Rational}
  {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

/-- The paid model tolerance fits the actual same-source coefficient comparison. -/
public theorem model_ready {firstBound fineBound firstFloor lastFloor : Rational}
    (paid : rows.PrimitivePayment whole firstBound)
    (request : DescendantPayment polynomial whole leaf reading epsilon paid.2.2.val)
    (comparison : rows.SeamCoefficientPayment whole firstBound fineBound firstFloor lastFloor request.2.val)
    (sameClearance : fineBound = firstBound)
    (readingPositive : 0 < normSq reading) (epsilonPositive : 0 < epsilon)
    {lower : Rational} (readingLower : lower ≤ normSq reading)
    (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4) :
    12 * comparison.bound * request.2.val ≤ normSq reading / 64 :=
  comparison.paid_leaf_model_budget paid sameClearance readingPositive epsilonPositive readingLower energyPaid
    request.2.property.1.le request.2.property.2

variable {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}
  {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {primitive : DensePrimitive polynomial localBox}
  {saved : PreparedTriangle primitive center radius epsilon reading}
  {extra : Nat} {parent : Fin coarse.leaves.length}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra}

/-- The paid absolute depth gives the original coarse coefficient margin on each positive native clip. -/
public theorem spatial_ready
    (request : DescendantPayment polynomial whole (coarse.leaves[parent.val]'parent.isLt).1.val reading epsilon bound)
    (later : request.depth coarseBudget.depth ≤ fineBudget.depth)
    (footprint : saved.DescendantFootprint coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) (positive : 0 < footprint.weight index)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : localBox = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
    (parentFits : (coarse.leaves[parent.val]'parent.isLt).1.val.Refines whole)
    (readingPositive : 0 < normSq reading) {lower : Rational} (readingLower : lower ≤ normSq reading)
    (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4) :
    normSq (polynomial.eval center - polynomial.eval (Box.Gaussian.Corners.lowerLeft (targetBox footprint index))) ≤
      normSq reading / 64 :=
  spatial_coefficient_gap_le footprint index positive radiusPositive epsilonPositive boxRead parentFits
    readingPositive readingLower energyPaid request.1 (request.ready depthRead later)

end LeafTriangle.DescendantPayment
end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive
