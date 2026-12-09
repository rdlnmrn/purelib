module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf
public import Purelib.Geometry.Rational.Affine.Triangle.Right.InteriorStars
public import Purelib.Integration.Energy.AffineTriangle.StarSubdivision
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Signed subdivision of the actual paid positive leaf triangle

The selected physical-sheet leaf's own original three indexed corners
bound the insertions. The original dense primitive supplies those outer
readings. The three interior values are the same once-evaluated cache of
the positive triangle; no evaluation there is repeated.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Riemann.Readings
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
  {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}

open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration.Energy
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)

namespace CanonicalPrimitive.LeafTriangle

variable {polynomial : CoefficientPolynomial} {whole localBox : Box}
  {primitive : DensePrimitive polynomial whole} {center reading : Canonical} {radius epsilon : Fraction.Rational}

/-- The resulting original ordered faces of the three interior stars. -/
@[expose] def starFaces (saved : LeafTriangle primitive localBox center radius epsilon reading)
    (first second third : Canonical) : List CoordinateTriangle :=
  let east := saved.2.values.east
  let north := saved.2.values.north
  [⟨first, second, east⟩, ⟨second, third, east⟩, ⟨third, first, north⟩,
    ⟨first, east, center⟩, ⟨center, east, north⟩, ⟨north, first, center⟩, ⟨east, third, north⟩]

/-- The original signed corner sum is the saved positive term and all six signed complementary terms.

The three interior primitive evaluations are consumed from the actual
prepared triangle. The three supplied boundary coordinates are evaluated
in the original whole-leaf polynomial retained by that preparation.
-/
theorem signed_stars (saved : LeafTriangle primitive localBox center radius epsilon reading)
    (first second third : Canonical) :
    let firstValue := Polygon.energyPrimitivePoint (primitive.value.eval first)
    let secondValue := Polygon.energyPrimitivePoint (primitive.value.eval second)
    let thirdValue := Polygon.energyPrimitivePoint (primitive.value.eval third)
    let centerValue := Polygon.energyPrimitivePoint saved.2.values.first
    let eastValue := Polygon.energyPrimitivePoint saved.2.values.second
    let northValue := Polygon.energyPrimitivePoint saved.2.values.third
    AffineTriangle.primitiveTriangleEnergy firstValue secondValue thirdValue =
      AffineTriangle.primitiveTriangleEnergy centerValue eastValue northValue +
        AffineTriangle.complementaryStarsEnergy firstValue secondValue thirdValue centerValue eastValue northValue ∧
      AffineTriangle.complementaryStarsEnergy firstValue secondValue thirdValue centerValue eastValue northValue <
        AffineTriangle.primitiveTriangleEnergy firstValue secondValue thirdValue := by
  dsimp only
  let a := Polygon.energyPrimitivePoint (primitive.value.eval first)
  let b := Polygon.energyPrimitivePoint (primitive.value.eval second)
  let c := Polygon.energyPrimitivePoint (primitive.value.eval third)
  let p := Polygon.energyPrimitivePoint saved.2.values.first
  let e := Polygon.energyPrimitivePoint saved.2.values.second
  let n := Polygon.energyPrimitivePoint saved.2.values.third
  let rest := AffineTriangle.complementaryStarsEnergy a b c p e n
  have identity := AffineTriangle.primitiveTriangleEnergy_nestedStars a b c p e n
  have positive := Arithmetic.add_lt_add_right_direct saved.2.energy_positive rest
  exact ⟨identity, ((show rest = 0 + rest by ring1).trans_lt positive).trans_eq identity.symm⟩

/-- Build the indexed incidence of the actual seven signed faces at the original physical-sheet triangle. -/
def prepareStarMesh (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    (saved : LeafTriangle primitive localBox prepared.point radius epsilon reading) :
    CoordinateTriangulation (saved.starFaces (mesh.vertices.coordinate neighborhood.triangle.first)
      (mesh.vertices.coordinate neighborhood.triangle.second)
      (mesh.vertices.coordinate neighborhood.triangle.third)) :=
  .build _

/-- Read the actual selected physical-sheet face at its original leaf corners. -/
private theorem original_corners (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap) :
    let box := (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val
    mesh.vertices.coordinate neighborhood.triangle.first = Corners.lowerLeft box ∧
      mesh.vertices.coordinate neighborhood.triangle.second = Corners.lowerRight box ∧
        mesh.vertices.coordinate neighborhood.triangle.third = Corners.upperRight box := by
  let position : Coordinates.FaceIndex coordinates :=
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
  let leaf := coordinates.leaf mesh position.1
  let quadrilateral := leaf.2.quadrilateralAt position.2.1
  have face : neighborhood.triangle = quadrilateral.firstTriangle := neighborhood.triangle_eq.trans
    ((congrArg mesh.triangulation.faces neighborhood.faceIndex_eq).trans
      (Coordinates.face_encode mesh coordinates position))
  have read := mesh.vertices.quadrilateral_coordinates leaf.2.corners position.2.1
  have quad := leaf.2.quadrilateralAt_eq position.2.1
  exact ⟨(congrArg (fun triangle : OrientedTriangle mesh.vertices.count =>
      mesh.vertices.coordinate triangle.first) face).trans
      ((congrArg (fun quad : IndexedQuadrilateral mesh.vertices.count =>
        mesh.vertices.coordinate quad.first) quad).trans read.1),
    (congrArg (fun triangle : OrientedTriangle mesh.vertices.count =>
      mesh.vertices.coordinate triangle.second) face).trans
      ((congrArg (fun quad : IndexedQuadrilateral mesh.vertices.count =>
        mesh.vertices.coordinate quad.second) quad).trans read.2.1),
    (congrArg (fun triangle : OrientedTriangle mesh.vertices.count =>
      mesh.vertices.coordinate triangle.third) face).trans
      ((congrArg (fun quad : IndexedQuadrilateral mesh.vertices.count =>
        mesh.vertices.coordinate quad.third) quad).trans read.2.2.1)⟩

/-- An east and north pair in the retained alignment square gives the nested stars of the physical leaf. -/
private theorem right_stars_inside (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    {step : Fraction.Rational} (stepPositive : 0 < step)
    (centerInside : neighborhood.box.Contains prepared.point)
    (eastInside : neighborhood.box.Contains (Triangle.Right.east prepared.point step))
    (northInside : neighborhood.box.Contains (Triangle.Right.north prepared.point step)) :
    let first := mesh.vertices.coordinate neighborhood.triangle.first
    let second := mesh.vertices.coordinate neighborhood.triangle.second
    let third := mesh.vertices.coordinate neighborhood.triangle.third
    Triangle.Right.NestedStarInterior first second third prepared.point
      (Triangle.Right.east prepared.point step) (Triangle.Right.north prepared.point step) := by
  dsimp only
  let box := (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val
  have proper : box.Proper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
  have corners := original_corners neighborhood
  obtain ⟨firstEq, secondEq, thirdEq⟩ := corners
  have strict (point : Canonical) (holds : neighborhood.box.Contains point) :
      Triangle.Right.StrictInterior (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box)
        point := by
    rw [← firstEq, ← secondEq, ← thirdEq]
    exact neighborhood.square.strict holds
  have inserted := Triangle.Right.interiorStars box proper prepared.point stepPositive
    (neighborhood.inside_leaf centerInside) (neighborhood.inside_leaf eastInside)
    (neighborhood.inside_leaf northInside)
    (strict _ centerInside) (strict _ eastInside) (strict _ northInside)
  exact Triangle.Right.NestedStarInterior.of_readbacks firstEq secondEq thirdEq rfl rfl inserted

/-- The three actual insertions use strict interior points at the original retained face and its named children. -/
theorem stars_inside (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    (saved : LeafTriangle primitive localBox prepared.point radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : localBox = Box.Square.Centered.Affine.centeredSquare prepared.point radius radiusPositive.le)
    (within : localBox.Refines neighborhood.box) :
    let first := mesh.vertices.coordinate neighborhood.triangle.first
    let second := mesh.vertices.coordinate neighborhood.triangle.second
    let third := mesh.vertices.coordinate neighborhood.triangle.third
    let east := saved.2.values.east
    let north := saved.2.values.north
    Triangle.Right.NestedStarInterior first second third prepared.point east north := by
  dsimp only
  let clipped := saved.2
  have tolerancePositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have stepRead := clipped.1.property
  have stepBounds := PrimitiveTriangleEnergy.triangleStep_bounds radiusPositive
    saved.1.val.remainderBound_nonnegative tolerancePositive
  have stepPositive : 0 < clipped.step := stepBounds.1.trans_eq stepRead.symm
  have stepWithin : clipped.step ≤ radius := stepRead.trans_le stepBounds.2.1
  have membership := Triangle.Right.inside prepared.point radiusPositive.le stepPositive.le stepWithin
  have inside (point : Canonical) (holds :
      (Box.Square.Centered.Affine.centeredSquare prepared.point radius radiusPositive.le).Contains point) :
      neighborhood.box.Contains point :=
    within.contains ((congrArg (fun box : Box => box.Contains point) boxRead).mpr holds)
  have standard := right_stars_inside neighborhood stepPositive
    (inside _ membership.1) (inside _ membership.2.1) (inside _ membership.2.2)
  exact Triangle.Right.NestedStarInterior.of_readbacks rfl rfl rfl
    clipped.values.east_eq clipped.values.north_eq standard

end CanonicalPrimitive.LeafTriangle

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
