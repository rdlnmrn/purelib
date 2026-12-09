module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf
public import Purelib.Riemann.Readings.PrimitiveTriangleEnergy.Triangle.Footprint
import Purelib.RootIsolation.Power.MeshCoords

/-! # The retained paid triangle on the real refined mesh footprint -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Riemann.Readings
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}

open Purelib.Algebra.FiniteSum.Fin (sumFin)

namespace CanonicalPrimitive.LeafTriangle

variable {polynomial : CoefficientPolynomial} {whole localBox : Box}
  {primitive : DensePrimitive polynomial whole} {reading : Canonical} {radius epsilon : Fraction.Rational}
  {fineBudget : Region.Budget cell clearance degree}

set_option cleanup.letToHave false in
/-- The saved physical leaf's paid triangle has its full signed coordinate area on the actual fine footprint.

The original neighborhood locates the paid triangle in the same retained
leaf. Its exact dyadic descendant boxes supply the complete clipped sum.
-/
public theorem descendant_footprint_area (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    (saved : LeafTriangle primitive localBox prepared.point radius epsilon reading)
    (fine : Mesh fineBudget) (extra : Nat) (depthRead : fineBudget.depth = budget.depth + extra)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : localBox = Box.Square.Centered.Affine.centeredSquare prepared.point radius radiusPositive.le)
    (within : localBox.Refines neighborhood.box) :
    let parent := Fin.cast coordinates.count_eq (Coordinates.firstRow mesh coordinates)
    ∀ footprint : saved.2.DescendantFootprint mesh fine extra depthRead parent,
      let area := sumFin footprint.weight
      area = saved.2.step ^ 2 / 2 ∧ 0 < area := by
  intro parent footprint
  exact saved.2.descendantFootprint_area mesh fine extra depthRead parent footprint radiusPositive
    epsilonPositive boxRead (fun _point pointInside => neighborhood.inside_leaf (within.contains pointInside))

end CanonicalPrimitive.LeafTriangle

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
