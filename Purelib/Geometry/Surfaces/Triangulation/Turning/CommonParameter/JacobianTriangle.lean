module
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.List.Permutation
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Plane.Metric.Frame.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.Normalization

/-! # Jacobian images of original face triangles

Actual rational-map fields, retained face occurrences, side and corner caches
and their original scan banks construct and calibrate the same boundary word.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Triangulation (FaceData Realization)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {map : RationalMap}

/-- Read the same original source-face coordinate at its actual bounded corner position. -/
@[expose] def point (face : Fin faceCount) (position : Fin 3) : Canonical :=
  let original := (inputs face).points position
  ⟨original.x, original.y⟩

/-- Read the same retained outgoing dissection ray of the original realized face. -/
@[expose] def ray (face : Fin faceCount) (position : Fin 3) : Point Rational :=
  (realization.face face).triangle.edgeVectorAt position

/-- The side-field type retains the original face, endpoint positions and cached outgoing ray. -/
@[expose] def SideField (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) (position : Fin 3) : Type _ :=
  Grid.Jacobian.Contraction expressions base (point (inputs := inputs) face position)
    (point (inputs := inputs) face (Corner.nextPosition position))
    (ray (realization := realization) face position)

/-- The exterior-corner field retains the same following source vertex and consecutive original side rays. -/
@[expose] def CornerField (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) (position : Fin 3) : Type _ :=
  Grid.Jacobian.Corner expressions base (point (inputs := inputs) face (Corner.nextPosition position))
    (ray (realization := realization) face position)
    (ray (realization := realization) face (Corner.nextPosition position))

/-- The three original side-field caches keep their actual face and position indices. -/
@[expose] def Sides (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical) : Type _ :=
  DependentVector (SideField (realization := realization) face expressions base)

/-- The three original exterior-corner caches keep those same face and preceding-side indices. -/
@[expose] def Corners (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical) : Type _ :=
  DependentVector (CornerField (realization := realization) face expressions base)

/-- Optional side entries are complete original contraction tuples at those same actual indices. -/
@[expose] def SideSeeds (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) : Type _ :=
  DependentVector fun position => Option (SideField (realization := realization) face expressions base position)

/-- Optional corner entries are complete original variable-ray tuples at those same actual indices. -/
@[expose] def CornerSeeds (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) : Type _ :=
  DependentVector fun position => Option (CornerField (realization := realization) face expressions base position)

/-- Adopt one complete original side or construct only its absent contraction caches.

The explicit branch returns a supplied tuple without evaluating the
original map/source/coefficient/Horner constructor. Missing entries use
that original constructor on the same actual face endpoints and ray.
-/
def sideField (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (saved : Option (SideField (realization := realization) face expressions base position)) :
    SideField (realization := realization) face expressions base position :=
  match saved with
  | some actual => actual
  | none => Grid.Jacobian.Contraction.ofMap expressions base (point (inputs := inputs) face position)
      (point (inputs := inputs) face (Corner.nextPosition position))
      (ray (realization := realization) face position)

/-- Adopt one complete original exterior corner or construct only its absent variable-ray caches. -/
def cornerField (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (saved : Option (CornerField (realization := realization) face expressions base position)) :
    CornerField (realization := realization) face expressions base position :=
  match saved with
  | some actual => actual
  | none => Grid.Jacobian.Corner.ofRays expressions base
      (point (inputs := inputs) face (Corner.nextPosition position))
      (ray (realization := realization) face position)
      (ray (realization := realization) face (Corner.nextPosition position))

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem sideField_some (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : SideField (realization := realization) face expressions base position) :
    sideField face expressions base position (some actual) = actual := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem sideField_none (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) :
    sideField (realization := realization) face expressions base position none =
      Grid.Jacobian.Contraction.ofMap expressions base (point (inputs := inputs) face position)
        (point (inputs := inputs) face (Corner.nextPosition position))
        (ray (realization := realization) face position) := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem cornerField_some (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : CornerField (realization := realization) face expressions base position) :
    cornerField face expressions base position (some actual) = actual := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem cornerField_none (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) :
    cornerField (realization := realization) face expressions base position none =
      Grid.Jacobian.Corner.ofRays expressions base (point (inputs := inputs) face (Corner.nextPosition position))
        (ray (realization := realization) face position)
        (ray (realization := realization) face (Corner.nextPosition position)) := by rfl

/-- Adopt the complete side family before materializing only the missing original position entries. -/
def sides (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (saved : Option (Sides (realization := realization) face expressions base))
    (seeds : SideSeeds (realization := realization) face expressions base) :
    Sides (realization := realization) face expressions base :=
  match saved with
  | some actual => actual
  | none => .ofFn fun position => sideField face expressions base position (seeds.get position)

/-- Adopt the complete corner family before materializing only the missing original position entries. -/
def corners (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (saved : Option (Corners (realization := realization) face expressions base))
    (seeds : CornerSeeds (realization := realization) face expressions base) :
    Corners (realization := realization) face expressions base :=
  match saved with
  | some actual => actual
  | none => .ofFn fun position => cornerField face expressions base position (seeds.get position)

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem sides_some (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (actual : Sides (realization := realization) face expressions base)
    (seeds : SideSeeds (realization := realization) face expressions base) :
    sides face expressions base (some actual) seeds = actual := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem corners_some (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (actual : Corners (realization := realization) face expressions base)
    (seeds : CornerSeeds (realization := realization) face expressions base) :
    corners face expressions base (some actual) seeds = actual := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem sides_none (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (seeds : SideSeeds (realization := realization) face expressions base) :
    sides face expressions base none seeds =
      DependentVector.ofFn (fun position => sideField face expressions base position (seeds.get position)) := by rfl

/-- The complete original factory equation retains the same supplied cache parents. -/
theorem corners_none (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (seeds : CornerSeeds (realization := realization) face expressions base) :
    corners face expressions base none seeds =
      DependentVector.ofFn (fun position => cornerField face expressions base position (seeds.get position)) := by rfl

/-- The coordinate view returns the same actual original face point. -/
theorem point_original (face : Fin faceCount) (position : Fin 3) :
    (⟨(point (inputs := inputs) face position).re,
      (point (inputs := inputs) face position).im⟩ : Point Rational) = (inputs face).points position := by
  apply Point.ext
  · rfl
  · rfl

/-- The retained side ray has its genuine original consecutive face endpoints. -/
theorem ray_original (face : Fin faceCount) (position : Fin 3) :
    ray (realization := realization) face position = Point.Vector.displacement
      ((inputs face).points position) ((inputs face).points (Corner.nextPosition position)) :=
  (realization.face face).edgeVector_readback position

/-- Every actual retained triangle side ray is nonzero by its original dissection orientation. -/
theorem ray_nonzero (face : Fin faceCount) (position : Fin 3) :
    ray (realization := realization) face position ≠ ⟨0, 0⟩ :=
  (realization.face face).triangle.edgeVectorAt_nonzero position

/-- Consecutive original side rays are independent at the actual following triangle vertex.

The next retained corner's oriented outgoing/incoming pair and its genuine
incoming-opposite-previous law derive this determinant. No ray, frame,
endpoint sample, triangle or candidate turn is rebuilt.
-/
theorem exterior_independent (face : Fin faceCount) (position : Fin 3) :
    (ray (realization := realization) face position).x *
        (ray (realization := realization) face (Corner.nextPosition position)).y -
      (ray (realization := realization) face position).y *
        (ray (realization := realization) face (Corner.nextPosition position)).x ≠ 0 := by
  have original := (realization.face face).triangle.edge_orientation (Corner.nextPosition position)
  rewrite [(realization.face face).next_rightVector position] at original
  change 0 < (ray (realization := realization) face (Corner.nextPosition position)).x *
      -(ray (realization := realization) face position).y -
    -(ray (realization := realization) face position).x *
      (ray (realization := realization) face (Corner.nextPosition position)).y at original
  have same : (ray (realization := realization) face (Corner.nextPosition position)).x *
      -(ray (realization := realization) face position).y -
    -(ray (realization := realization) face position).x *
      (ray (realization := realization) face (Corner.nextPosition position)).y =
    (ray (realization := realization) face position).x *
        (ray (realization := realization) face (Corner.nextPosition position)).y -
      (ray (realization := realization) face position).y *
        (ray (realization := realization) face (Corner.nextPosition position)).x := by ring1
  exact fun zero => original.ne' (same.trans zero)

/-- Every absent whole-side bank retains the actual selected entry's original Some/None constructor. -/
theorem sides_entry (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (seeds : SideSeeds (realization := realization) face expressions base) (position : Fin 3) :
    (sides face expressions base none seeds).get position =
      sideField face expressions base position (seeds.get position) := by
  have original := congrArg (fun bank : Sides (realization := realization) face expressions base => bank.get position)
    (sides_none face expressions base seeds)
  exact original.trans (DependentVector.ofFn_get _ position)

/-- Every absent whole-corner bank retains the actual selected entry's original Some/None constructor. -/
theorem corners_entry (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (seeds : CornerSeeds (realization := realization) face expressions base) (position : Fin 3) :
    (corners face expressions base none seeds).get position =
      cornerField face expressions base position (seeds.get position) := by
  have original := congrArg (fun bank : Corners (realization := realization) face expressions base => bank.get position)
    (corners_none face expressions base seeds)
  exact original.trans (DependentVector.ofFn_get _ position)

/-- The exact squared Euclidean size of the original outgoing ray supplies its side floor. -/
@[expose] def vectorFloor (face : Fin faceCount) (position : Fin 3) : Rational :=
  (ray (realization := realization) face position).x ^ 2 +
    (ray (realization := realization) face position).y ^ 2

/-- Original triangle orientation derives strict positivity of that exact same ray floor. -/
theorem vectorFloor_positive (face : Fin faceCount) (position : Fin 3) :
    0 < vectorFloor (realization := realization) face position := by
  let first := ray (realization := realization) face position
  let last := ray (realization := realization) face (Corner.nextPosition position)
  have positive := Point.Vector.affineNormSqFloor_pos first last (exterior_independent face position)
  have lower := Point.Vector.affine_normSq_lower first last (0 : Rational)
  have endpoint : (1 - 0) * first.x + 0 * last.x = first.x ∧
      (1 - 0) * first.y + 0 * last.y = first.y := ⟨by ring1, by ring1⟩
  rewrite [endpoint.1, endpoint.2] at lower
  exact positive.trans_le lower

/-- The side preparation type retains the original field, two Horner caches and geometrically derived floor. -/
@[expose] def SidePrepared (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) (position : Fin 3)
    (actual : SideField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational) : Type _ :=
  {prepared : Grid.Prepared Box.unit (actual.coordinates 0) (actual.coordinates 1)
      actual.horizontalBounds actual.verticalBounds
      (denominatorFloor ^ 2 * (determinantFloor * vectorFloor (realization := realization) face position / upper)) //
    Grid.CanonicalVertices prepared}

/-- The corner preparation type retains the original field and its genuine affine-ray floor. -/
@[expose] def CornerPrepared (face : Fin faceCount) (expressions : RationalMap.Expressions map)
    (base : Canonical) (position : Fin 3)
    (actual : CornerField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational) : Type _ :=
  {prepared : Grid.Prepared Box.unit (actual.coordinates 0) (actual.coordinates 1)
      actual.horizontalBounds actual.verticalBounds
      (denominatorFloor ^ 2 * (determinantFloor * Point.Vector.affineNormSqFloor
        (ray (realization := realization) face position)
        (ray (realization := realization) face (Corner.nextPosition position)) / upper)) //
    Grid.CanonicalVertices prepared}

/-- Adopt an original prepared side or construct only its absent grid from true original finite bounds.

The exact original ray square supplies the vector payment. Genuine source
box coverage, the original Jacobian determinant/entry bounds and the
retained field's raw-denominator payment feed the existing grid builder;
no image floor, desired winding or turn equation is supplied.
-/
def prepareSide (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : SideField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational)
    (saved : Option (SidePrepared face expressions base position actual denominatorFloor determinantFloor upper))
    (box : Box) (baseInside : box.Contains base)
    (firstInside : box.Contains (point (inputs := inputs) face position))
    (lastInside : box.Contains (point (inputs := inputs) face (Corner.nextPosition position)))
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ actual.source.denominator.eval
        (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) :
    SidePrepared face expressions base position actual denominatorFloor determinantFloor upper :=
  match saved with
  | some retained => retained
  | none => actual.prepare box baseInside firstInside lastInside denominatorFloor determinantFloor
      (vectorFloor (realization := realization) face position) upper denominatorPositive determinantPositive
      (vectorFloor_positive face position) upperPositive (Basic.le_refl _) bounds
      denominatorLower

/-- Adopt an original prepared exterior corner or construct only its absent grid from the same genuine bounds.

The original next-corner orientation derives independence of the two
actual consecutive side rays. Their existing affine-ray floor, the same
source-domain bounds and this field's own denominator certificate supply
all quantitative inputs to the original preparation constructor.
-/
def prepareCorner (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : CornerField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational)
    (saved : Option (CornerPrepared face expressions base position actual denominatorFloor determinantFloor upper))
    (box : Box) (baseInside : box.Contains base)
    (vertexInside : box.Contains (point (inputs := inputs) face (Corner.nextPosition position)))
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ actual.source.denominator.eval
        (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2) :
    CornerPrepared face expressions base position actual denominatorFloor determinantFloor upper :=
  match saved with
  | some retained => retained
  | none => Grid.Jacobian.Corner.prepare expressions box base
      (point (inputs := inputs) face (Corner.nextPosition position))
      (ray (realization := realization) face position)
      (ray (realization := realization) face (Corner.nextPosition position))
      baseInside vertexInside (exterior_independent face position)
      actual.points actual.vectors actual.result actual.points_original actual.vectors_original actual.result_original
      actual.source actual.coordinates actual.coordinates_original actual.horizontalBounds actual.verticalBounds
      actual.horizontal_original actual.vertical_original denominatorFloor determinantFloor upper
      denominatorPositive determinantPositive upperPositive bounds denominatorLower

section PreparedSideEquations

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : SideField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational)
    (box : Box) (baseInside : box.Contains base)
    (firstInside : box.Contains (point (inputs := inputs) face position))
    (lastInside : box.Contains (point (inputs := inputs) face (Corner.nextPosition position)))
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ actual.source.denominator.eval
        (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)

/-- The complete public some factory equation retains the same original preparation cache. -/
theorem prepareSide_some
    (retained : SidePrepared face expressions base position actual denominatorFloor determinantFloor upper) :
    prepareSide face expressions base position actual denominatorFloor determinantFloor upper
      (some retained) box baseInside firstInside lastInside
      denominatorPositive determinantPositive upperPositive bounds denominatorLower =
    retained := by rfl

/-- The complete public none factory equation retains the same original preparation cache. -/
theorem prepareSide_none :
    prepareSide face expressions base position actual denominatorFloor determinantFloor upper
      none box baseInside firstInside lastInside
      denominatorPositive determinantPositive upperPositive bounds denominatorLower =
    actual.prepare box baseInside firstInside lastInside denominatorFloor determinantFloor
      (vectorFloor (realization := realization) face position) upper denominatorPositive determinantPositive
      (vectorFloor_positive face position) upperPositive (Basic.le_refl _) bounds
      denominatorLower := by rfl

end PreparedSideEquations

section PreparedCornerEquations

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : CornerField (realization := realization) face expressions base position)
    (denominatorFloor determinantFloor upper : Rational)
    (box : Box) (baseInside : box.Contains base)
    (vertexInside : box.Contains (point (inputs := inputs) face (Corner.nextPosition position)))
    (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
    (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
    (denominatorLower : ∀ parameters : Canonical, Box.unit.Contains parameters →
      denominatorFloor ≤ actual.source.denominator.eval
        (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)

/-- The complete public some factory equation retains the same original preparation cache. -/
theorem prepareCorner_some
    (retained : CornerPrepared face expressions base position actual denominatorFloor determinantFloor upper) :
    prepareCorner face expressions base position actual denominatorFloor determinantFloor upper
      (some retained) box baseInside vertexInside
      denominatorPositive determinantPositive upperPositive bounds denominatorLower =
    retained := by rfl

/-- The complete public none factory equation retains the same original preparation cache. -/
theorem prepareCorner_none :
    prepareCorner face expressions base position actual denominatorFloor determinantFloor upper
      none box baseInside vertexInside
      denominatorPositive determinantPositive upperPositive bounds denominatorLower =
    Grid.Jacobian.Corner.prepare expressions box base
      (point (inputs := inputs) face (Corner.nextPosition position))
      (ray (realization := realization) face position)
      (ray (realization := realization) face (Corner.nextPosition position))
      baseInside vertexInside (exterior_independent face position)
      actual.points actual.vectors actual.result actual.points_original actual.vectors_original actual.result_original
      actual.source actual.coordinates actual.coordinates_original actual.horizontalBounds actual.verticalBounds
      actual.horizontal_original actual.vertical_original denominatorFloor determinantFloor upper
      denominatorPositive determinantPositive upperPositive bounds denominatorLower := by rfl

end PreparedCornerEquations

section ConnectorValues

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (position : Fin 3) (box : Box) (baseInside : box.Contains base)
  (verticesInside : ∀ position : Fin 3, box.Contains (point (inputs := inputs) face position))
  (determinantFloor upper : Rational) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)

include baseInside verticesInside bounds

/-- The true original shared vertex identifies the entire side-to-corner connector with its positive clearing.

The same original box coverage supplies the actual map domain at every
radial parameter. Both complete whole-side banks keep their original
polynomial restriction parents; the quotient retains their independent
squared clearing denominators and the reflected source parameter.
-/
theorem leaving (side : SideField (realization := realization) face expressions base position)
    (corner : CornerField (realization := realization) face expressions base position)
    (sideWhole : Grid.WholeSides (side.coordinates 0) (side.coordinates 1) Box.unit)
    (cornerWhole : Grid.WholeSides (corner.coordinates 0) (corner.coordinates 1) Box.unit)
    (parameter time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let ratio := corner.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2
    0 < ratio ∧ Path.value (cornerWhole.edges 0) parameter time =
      Pair.scale ratio (Path.value (sideWhole.edges 2) parameter (1 - time)) := by
  have domain := (bounds (Affine.line base
    (point (inputs := inputs) face (Corner.nextPosition position) - base) time)
    (Box.contains_line baseInside (verticesInside (Corner.nextPosition position)) inside)).1
  exact corner.leaving_scaled side rfl (cornerWhole.original 0) (sideWhole.original 2) time domain

/-- The next original side has the entire entering connector dictated by the same corner and actual next ray. -/
theorem entering
    (corner : CornerField (realization := realization) face expressions base position)
    (side : SideField (realization := realization) face expressions base (Corner.nextPosition position))
    (cornerWhole : Grid.WholeSides (corner.coordinates 0) (corner.coordinates 1) Box.unit)
    (sideWhole : Grid.WholeSides (side.coordinates 0) (side.coordinates 1) Box.unit)
    (parameter time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let ratio := corner.source.denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
      side.source.denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2
    0 < 1 / ratio ∧ Path.value (sideWhole.edges 0) parameter time =
      Pair.scale (1 / ratio)
        (Path.value (cornerWhole.edges 2) parameter (1 - time)) := by
  have domain := (bounds (Affine.line base
    (point (inputs := inputs) face (Corner.nextPosition position) - base) time)
    (Box.contains_line baseInside (verticesInside (Corner.nextPosition position)) inside)).1
  exact corner.entering_scaled side rfl (cornerWhole.original 2) (sideWhole.original 0) time domain

end ConnectorValues

/-- The six actual occurrences alternate each original side with its exterior corner at the following vertex. -/
@[expose] def order : VectorData (Bool × Fin 3) 6 :=
  .cons (false, 0) (.cons (true, 0) (.cons (false, 1)
    (.cons (true, 1) (.cons (false, 2) (.cons (true, 2) .nil)))))

section Geometry

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)
  (denominatorFloor determinantFloor upper : Rational)

/-- Each ordered occurrence reads its original polynomial pair without replaying its source constructor. -/
@[expose] def coordinates (index : Fin 6) : VectorData (Sparse Rational 2) 2 :=
  match (order index).1 with
  | false => (sideFields.get (order index).2).coordinates
  | true => (cornerFields.get (order index).2).coordinates

/-- Read the same original horizontal Horner cache of the selected occurrence. -/
@[expose] def horizontalBounds (index : Fin 6) : Horner :=
  match (order index).1 with
  | false => (sideFields.get (order index).2).horizontalBounds
  | true => (cornerFields.get (order index).2).horizontalBounds

/-- Read the same original vertical Horner cache of the selected occurrence. -/
@[expose] def verticalBounds (index : Fin 6) : Horner :=
  match (order index).1 with
  | false => (sideFields.get (order index).2).verticalBounds
  | true => (cornerFields.get (order index).2).verticalBounds

/-- Read the actual selected clearing source's original denominator table. -/
@[expose] def denominator (index : Fin 6) : Sparse Rational 2 :=
  match (order index).1 with
  | false => (sideFields.get (order index).2).source.denominator
  | true => (cornerFields.get (order index).2).source.denominator

/-- The true side-ray square or independent affine-ray floor determines the occurrence's image payment. -/
@[expose] def floor (index : Fin 6) : Rational :=
  denominatorFloor ^ 2 * (determinantFloor *
    (match (order index).1 with
    | false => vectorFloor (realization := realization) face (order index).2
    | true => Point.Vector.affineNormSqFloor
        (ray (realization := realization) face (order index).2)
        (ray (realization := realization) face (Corner.nextPosition (order index).2))) / upper)

/-- One preparation retains the exact selected field, polynomial tables, Horner caches and derived floor. -/
@[expose] def Preparation (index : Fin 6) : Type _ :=
  {actual : Grid.Prepared Box.unit
    (coordinates face expressions base sideFields cornerFields index 0)
    (coordinates face expressions base sideFields cornerFields index 1)
    (horizontalBounds face expressions base sideFields cornerFields index)
    (verticalBounds face expressions base sideFields cornerFields index)
    (floor (realization := realization) face denominatorFloor determinantFloor upper index) //
      Grid.CanonicalVertices actual}

/-- The preparation family retains all six original face-position occurrences in their actual alternating order. -/
@[expose] def Preparations : Type _ :=
  DependentVector (Preparation face expressions base sideFields cornerFields denominatorFloor determinantFloor upper)

variable (box : Box) (baseInside : box.Contains base)
  (verticesInside : ∀ position : Fin 3, box.Contains (point (inputs := inputs) face position))
  (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
  (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
  (denominatorLower : ∀ (index : Fin 6) (parameters : Canonical), Box.unit.Contains parameters →
    denominatorFloor ≤ (denominator face expressions base sideFields cornerFields index).eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)

section Floors

include denominatorPositive determinantPositive upperPositive

/-- The exact original side or independent affine-ray payment gives each occurrence a positive image floor. -/
theorem floor_positive (index : Fin 6) :
    0 < floor (realization := realization) face denominatorFloor determinantFloor upper index := by
  cases original : (order index).1
  · dsimp only [floor]
    rewrite [original]
    exact Grid.Jacobian.floor_positive _ _ _ _ denominatorPositive determinantPositive
      (vectorFloor_positive face (order index).2) upperPositive
  · dsimp only [floor]
    rewrite [original]
    exact Grid.Jacobian.floor_positive _ _ _ _ denominatorPositive determinantPositive
      (Point.Vector.affineNormSqFloor_pos _ _ (exterior_independent face (order index).2)) upperPositive

include baseInside verticesInside bounds denominatorLower

/-- Original map coverage and its retained source denominators derive the true whole-image floor at every occurrence. -/
theorem image_floor (index : Fin 6) : Grid.ImageFloor
    (coordinates face expressions base sideFields cornerFields index 0)
    (coordinates face expressions base sideFields cornerFields index 1) Box.unit
    (floor (realization := realization) face denominatorFloor determinantFloor upper index) := by
  intro parameters inside
  cases original : (order index).1
  · let actual := sideFields.get (order index).2
    have payment (parameters : Canonical) (inside : Box.unit.Contains parameters) :
        denominatorFloor ≤ actual.source.denominator.eval
          (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
      have bounded := denominatorLower index parameters inside
      change denominatorFloor ≤ (match (order index).1 with
        | false => (sideFields.get (order index).2).source.denominator
        | true => (cornerFields.get (order index).2).source.denominator).eval
          (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 at bounded
      rewrite [original] at bounded
      exact bounded
    have retained := Grid.Jacobian.image_floor expressions box base
      (point (inputs := inputs) face (order index).2)
      (point (inputs := inputs) face (Corner.nextPosition (order index).2))
      (ray (realization := realization) face (order index).2)
      baseInside (verticesInside (order index).2) (verticesInside (Corner.nextPosition (order index).2))
      actual.direction actual.points actual.composition.1 actual.direction_original actual.points_original
      actual.parameterSource actual.composition.2 actual.source actual.coordinates actual.coordinates_original
      denominatorFloor determinantFloor (vectorFloor (realization := realization) face (order index).2) upper
      denominatorPositive determinantPositive (vectorFloor_positive face (order index).2) upperPositive
      (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) bounds payment parameters inside
    dsimp only [coordinates, floor]
    rewrite [original]
    exact retained
  · let actual := cornerFields.get (order index).2
    have payment (parameters : Canonical) (inside : Box.unit.Contains parameters) :
        denominatorFloor ≤ actual.source.denominator.eval
          (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
      have bounded := denominatorLower index parameters inside
      change denominatorFloor ≤ (match (order index).1 with
        | false => (sideFields.get (order index).2).source.denominator
        | true => (cornerFields.get (order index).2).source.denominator).eval
          (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 at bounded
      rewrite [original] at bounded
      exact bounded
    have retained := Grid.Jacobian.Corner.image_floor expressions box base
      (point (inputs := inputs) face (Corner.nextPosition (order index).2))
      (ray (realization := realization) face (order index).2)
      (ray (realization := realization) face (Corner.nextPosition (order index).2))
      baseInside (verticesInside (Corner.nextPosition (order index).2)) (exterior_independent face (order index).2)
      actual.points actual.vectors actual.result actual.points_original actual.vectors_original actual.result_original
      actual.source actual.coordinates actual.coordinates_original denominatorFloor determinantFloor upper
      denominatorPositive determinantPositive upperPositive bounds payment parameters inside
    dsimp only [coordinates, floor]
    rewrite [original]
    exact retained

end Floors

/-- Adopt one complete prepared occurrence or construct only its absent original side/corner grid. -/
def prepare (index : Fin 6)
    (saved : Option (Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index)) :
    Preparation face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index :=
  match saved with
  | some actual => actual
  | none =>
    match original : (order index).1 with
    | false => by
      have payment (parameters : Canonical) (inside : Box.unit.Contains parameters) :
          denominatorFloor ≤ (sideFields.get (order index).2).source.denominator.eval
            (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
        have bounded := denominatorLower index parameters inside
        change denominatorFloor ≤ (match (order index).1 with
          | false => (sideFields.get (order index).2).source.denominator
          | true => (cornerFields.get (order index).2).source.denominator).eval
            (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 at bounded
        rewrite [original] at bounded
        exact bounded
      have actual := prepareSide face expressions base (order index).2 (sideFields.get (order index).2)
        denominatorFloor determinantFloor upper none box baseInside (verticesInside (order index).2)
        (verticesInside (Corner.nextPosition (order index).2)) denominatorPositive determinantPositive upperPositive
        bounds payment
      change {actual : Grid.Prepared Box.unit _ _ _ _ _ // Grid.CanonicalVertices actual}
      dsimp only [coordinates, horizontalBounds, verticalBounds, floor]
      rewrite [original]
      exact actual
    | true => by
      have payment (parameters : Canonical) (inside : Box.unit.Contains parameters) :
          denominatorFloor ≤ (cornerFields.get (order index).2).source.denominator.eval
            (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 := by
        have bounded := denominatorLower index parameters inside
        change denominatorFloor ≤ (match (order index).1 with
          | false => (sideFields.get (order index).2).source.denominator
          | true => (cornerFields.get (order index).2).source.denominator).eval
            (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2 at bounded
        rewrite [original] at bounded
        exact bounded
      have actual := prepareCorner face expressions base (order index).2 (cornerFields.get (order index).2)
        denominatorFloor determinantFloor upper none box baseInside
        (verticesInside (Corner.nextPosition (order index).2)) denominatorPositive determinantPositive upperPositive
        bounds payment
      change {actual : Grid.Prepared Box.unit _ _ _ _ _ // Grid.CanonicalVertices actual}
      dsimp only [coordinates, horizontalBounds, verticalBounds, floor]
      rewrite [original]
      exact actual

end Geometry

section WholeBoundaryViews

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)

/-- The six complete original whole-side tuples retain their Gaussian geometry and independent original scans. -/
@[expose] def WholeBoundaries : Type _ :=
  DependentVector fun index => Grid.WholeSides
    (coordinates face expressions base sideFields cornerFields index 0)
    (coordinates face expressions base sideFields cornerFields index 1) Box.unit

variable (whole : WholeBoundaries face expressions base sideFields cornerFields)

/-- One original whole-side path bank keeps its exact four bounded independent comparisons at the supplied parameter. -/
@[expose] def WholeComparison (index : Fin 6) (parameter : Rational) : Type _ :=
  DependentVector fun boundary => Comparison ((whole.get index).edges boundary) parameter

/-- The target-parameter comparison bank retains the same six complete original whole-side path parents. -/
@[expose] def WholeComparisons (parameter : Rational) : Type _ :=
  DependentVector fun index => WholeComparison face expressions base sideFields cornerFields whole index parameter

variable {parameter : Rational}
  (compared : WholeComparisons face expressions base sideFields cornerFields whole parameter)

/-- Each raw reversal retains the same original raw edge and its complete supplied target-parameter scan parent. -/
@[expose] def Backwards : Type _ :=
  {bank : DependentVector fun index => Reversal ((whole.get index).edges 3).reverse parameter //
    ∀ index, bank.get index = Reversal.ofComparison ((compared.get index).get 3)}

end WholeBoundaryViews

section OccurrenceEntries

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)
  (denominatorFloor determinantFloor upper : Rational)

/-- A complete occurrence retains its same actual face-indexed preparation and coherent original filled boundary. -/
@[expose] def Entry (index : Fin 6) : Type _ :=
  (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) ×
    Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property

/-- The six complete original occurrences retain their real source face and alternating position word. -/
@[expose] def Entries : Type _ :=
  DependentVector (Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper)

variable (box : Box) (baseInside : box.Contains base)
  (verticesInside : ∀ position : Fin 3, box.Contains (point (inputs := inputs) face position))
  (denominatorPositive : 0 < denominatorFloor) (determinantPositive : 0 < determinantFloor)
  (upperPositive : 0 < upper) (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
  (denominatorLower : ∀ (index : Fin 6) (parameters : Canonical), Box.unit.Contains parameters →
    denominatorFloor ≤ (denominator face expressions base sideFields cornerFields index).eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) ^ 2)

/-- Construct one missing actual occurrence from its original field and genuine covered-map payments.

The complete Some branch retains all original parents before any missing
stage callback. Otherwise only absent preparation and boundary stages
run; their floors and mesh depth come from the original ray, Jacobian,
source-denominator and Horner caches through the original constructors.
-/
def entry (index : Fin 6)
    (saved : Option (Entry face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index))
    (preparationSeed : Option (Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index))
    (boundarySeed : (prepared : Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index) →
        Option (Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property))
    (fillingSeed : (prepared : Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index) → Option (Grid.Filled prepared.val))
    (decompositionSeed : (prepared : Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index) → Option (Grid.FilledBoundary.Decomposition prepared.val))
    (codeSeed : (prepared : Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index) → (decomposed : Grid.FilledBoundary.Decomposition prepared.val) →
        Option (Grid.FilledBoundary.Codes prepared.val decomposed))
    (slotSeed : (prepared : Preparation face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper index) → (filled : Grid.Filled prepared.val) →
        (decomposed : Grid.FilledBoundary.Decomposition prepared.val) →
        (coded : Grid.FilledBoundary.Codes prepared.val decomposed) →
          Option (Grid.FilledBoundary.Slots prepared.val Normalization.unit_proper prepared.property
            filled decomposed coded))
    (wholeSeed : Option (Grid.WholeSides
      (coordinates face expressions base sideFields cornerFields index 0)
      (coordinates face expressions base sideFields cornerFields index 1) Box.unit)) :
    Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index :=
  match saved with
  | some actual => actual
  | none =>
    let prepared := prepare face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper box baseInside verticesInside
      denominatorPositive determinantPositive upperPositive bounds denominatorLower index preparationSeed
    let boundary := match boundarySeed prepared with
      | some actual => actual
      | none => Grid.FilledBoundary.prepare prepared.val Normalization.unit_proper prepared.property
          none (fillingSeed prepared) (decompositionSeed prepared)
          (codeSeed prepared) (slotSeed prepared) wholeSeed
          (floor_positive face denominatorFloor determinantFloor upper
            denominatorPositive determinantPositive upperPositive index)
          (image_floor face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
            box baseInside verticesInside denominatorPositive determinantPositive upperPositive bounds
            denominatorLower index)
    ⟨prepared, boundary⟩

section EntryFactoryEquations

variable (index : Fin 6)
  (preparationSeed : Option (Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index))
  (boundarySeed : (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) →
      Option (Grid.FilledBoundary prepared.val Normalization.unit_proper prepared.property))
  (fillingSeed : (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) → Option (Grid.Filled prepared.val))
  (decompositionSeed : (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) → Option (Grid.FilledBoundary.Decomposition prepared.val))
  (codeSeed : (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) → (decomposed : Grid.FilledBoundary.Decomposition prepared.val) →
      Option (Grid.FilledBoundary.Codes prepared.val decomposed))
  (slotSeed : (prepared : Preparation face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper index) → (filled : Grid.Filled prepared.val) →
      (decomposed : Grid.FilledBoundary.Decomposition prepared.val) →
      (coded : Grid.FilledBoundary.Codes prepared.val decomposed) →
        Option (Grid.FilledBoundary.Slots prepared.val Normalization.unit_proper prepared.property
          filled decomposed coded))
  (wholeSeed : Option (Grid.WholeSides
    (coordinates face expressions base sideFields cornerFields index 0)
    (coordinates face expressions base sideFields cornerFields index 1) Box.unit))

/-- A complete supplied occurrence is returned before any preparation or boundary callback. -/
theorem entry_some
    (actual : Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index) :
    entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
      box baseInside verticesInside denominatorPositive determinantPositive upperPositive bounds denominatorLower
      index (some actual) preparationSeed boundarySeed fillingSeed decompositionSeed codeSeed slotSeed wholeSeed =
      actual := by rfl

/-- An absent occurrence uses exactly its retained selected preparation and coherent boundary constructor. -/
theorem entry_none :
    entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
      box baseInside verticesInside denominatorPositive determinantPositive upperPositive bounds denominatorLower
      index none preparationSeed boundarySeed fillingSeed decompositionSeed codeSeed slotSeed wholeSeed =
      let prepared := prepare face expressions base sideFields cornerFields
        denominatorFloor determinantFloor upper box baseInside verticesInside
        denominatorPositive determinantPositive upperPositive bounds denominatorLower index preparationSeed
      let boundary := match boundarySeed prepared with
        | some actual => actual
        | none => Grid.FilledBoundary.prepare prepared.val Normalization.unit_proper prepared.property
            none (fillingSeed prepared) (decompositionSeed prepared)
            (codeSeed prepared) (slotSeed prepared) wholeSeed
            (floor_positive face denominatorFloor determinantFloor upper
              denominatorPositive determinantPositive upperPositive index)
            (image_floor face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
              box baseInside verticesInside denominatorPositive determinantPositive upperPositive bounds
              denominatorLower index)
      ⟨prepared, boundary⟩ := by rfl

end EntryFactoryEquations

end OccurrenceEntries

section OccurrenceBanks

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)
  (denominatorFloor determinantFloor upper : Rational)

/-- Materialize only missing complete occurrences, keeping supplied banks and entries before the delayed builder. -/
def entries
    (saved : Option (Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper))
    (seeds : DependentVector fun index => Option
      (Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index))
    (missing : (index : Fin 6) →
      Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index) :
    Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper :=
  match saved with
  | some actual => actual
  | none => .ofFn fun index => match seeds.get index with
    | some actual => actual
    | none => missing index

section BankFactoryEquations

variable
  (seeds : DependentVector fun index => Option
    (Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index))
  (missing : (index : Fin 6) →
    Entry face expressions base sideFields cornerFields denominatorFloor determinantFloor upper index)

/-- A supplied six-occurrence bank survives unchanged before either seeds or the delayed builder are read. -/
theorem entries_some
    (actual : Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper) :
    entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
      (some actual) seeds missing = actual := by rfl

/-- A missing bank retains each supplied entry and runs the delayed original builder only for absent entries. -/
theorem entries_none :
    entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper none seeds missing =
      .ofFn (fun index => match seeds.get index with
        | some actual => actual
        | none => missing index) := by rfl

/-- Each complete entry reads its exact supplied cache or the corresponding original missing-entry result. -/
theorem entries_get (index : Fin 6) :
    (entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper
      none seeds missing).get index =
      match seeds.get index with
      | some actual => actual
      | none => missing index := by
  have factory := congrArg (fun bank : Entries face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper => bank.get index)
    (entries_none face expressions base sideFields cornerFields denominatorFloor determinantFloor upper seeds missing)
  exact factory.trans (DependentVector.ofFn_get _ index)

end BankFactoryEquations

/-- Read the exact retained whole-side tuple of each complete original occurrence, without any rebuilding. -/
def entryWholes
    (actual : Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper) :
    WholeBoundaries face expressions base sideFields cornerFields :=
  actual.map fun _ original _ => original.2.whole

/-- Each mapped whole-side entry is the complete original tuple stored in its same indexed occurrence. -/
theorem entryWholes_original
    (actual : Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper)
    (index : Fin 6) :
    (entryWholes face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper actual).get index =
      (actual.get index).2.whole := by
  dsimp only [entryWholes]
  exact DependentVector.map_get _ _ index

end OccurrenceBanks

section ReflectedConnectors

/-- The same whole restriction reads its exact two coordinates at every positive or auxiliary scalar parameter. -/
private theorem whole_value {horizontal vertical : Sparse Rational 2} {box : Box}
    (actual : Grid.WholeSides horizontal vertical box) (parameter : Rational) (boundary : Fin 4) (time : Rational) :
    Path.value (actual.edges boundary) parameter time =
      let point := Affine.line (Grid.WholeSides.start box boundary)
        (Grid.WholeSides.finish box boundary - Grid.WholeSides.start box boundary) time
      let image := Grid.image horizontal vertical point
      (⟨image.x, image.y⟩ : Pair Rational parameter) := by
  have original := actual.value boundary time
  exact Pair.ext (congrArg (fun value : Pair Rational 1 => value.re) original)
    (congrArg (fun value : Pair Rational 1 => value.im) original)

/-- The six retained occurrences keep their original alternating side/corner order without a chosen winding. -/
@[expose] def word : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- The actual next occurrence follows a side by its exterior corner and a corner by the next triangle side. -/
@[expose] def successor (index : Fin 6) : Fin 6 :=
  (VectorData.cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 (.cons 0 .nil)))))) index

/-- The actual six-item successor preserves each original occurrence and its multiplicity. -/
theorem successor_order : List.Perm (word.map successor) word := by
  change List.Perm [(1 : Fin 6), 2, 3, 4, 5, 0] [0, 1, 2, 3, 4, 5]
  exact Purelib.Data.List.Permutation.symm
    (Purelib.Data.List.Permutation.move_head (0 : Fin 6) [1, 2, 3, 4, 5] [])

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)
  (denominatorFloor determinantFloor upper : Rational)
variable (whole : WholeBoundaries face expressions base sideFields cornerFields)

/-- Read both genuine independent clearing factors of the actual reflected connector at its original occurrence. -/
@[expose] def ratio (index : Fin 6) (time : Rational) : Rational :=
  match (order index).1 with
  | false => (cornerFields.get (order index).2).source.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
      (sideFields.get (order index).2).source.denominator.eval
        (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2
  | true => 1 / ((cornerFields.get (order index).2).source.denominator.eval
        (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2 /
      (sideFields.get (Corner.nextPosition (order index).2)).source.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)

/-- Every actual successor has its whole reflected connector geometry from the original shared vertex and ray.

The two different original clearing sources remain in the positive ratio.
No endpoint-only matching, scanner identity or proposed sum is supplied;
each of the six original occurrences uses the corresponding original
leaving or entering coefficient law over the true covered radial path.
-/
theorem reflected (box : Box) (baseInside : box.Contains base)
    (verticesInside : ∀ position : Fin 3, box.Contains (point (inputs := inputs) face position))
    (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper)
    (parameter : Rational) (index : Fin 6) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < ratio face expressions base sideFields cornerFields index time ∧
      Path.value ((whole.get (successor index)).edges 0) parameter time =
        Pair.scale (ratio face expressions base sideFields cornerFields index time)
          (Path.value ((whole.get index).edges 2) parameter (1 - time)) := by
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun next =>
    Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun last =>
      Fin.cases ?_ (fun final => Fin.cases ?_ (fun empty => Fin.elim0 empty) final) last) remaining) next) rest) index
  · exact leaving face expressions base 0 box baseInside verticesInside determinantFloor upper bounds
      (sideFields.get 0) (cornerFields.get 0) (whole.get 0) (whole.get 1) parameter time inside
  · exact entering face expressions base 0 box baseInside verticesInside determinantFloor upper bounds
      (cornerFields.get 0) (sideFields.get 1) (whole.get 1) (whole.get 2) parameter time inside
  · exact leaving face expressions base 1 box baseInside verticesInside determinantFloor upper bounds
      (sideFields.get 1) (cornerFields.get 1) (whole.get 2) (whole.get 3) parameter time inside
  · exact entering face expressions base 1 box baseInside verticesInside determinantFloor upper bounds
      (cornerFields.get 1) (sideFields.get 2) (whole.get 3) (whole.get 4) parameter time inside
  · exact leaving face expressions base 2 box baseInside verticesInside determinantFloor upper bounds
      (sideFields.get 2) (cornerFields.get 2) (whole.get 4) (whole.get 5) parameter time inside
  · exact entering face expressions base 2 box baseInside verticesInside determinantFloor upper bounds
      (cornerFields.get 2) (sideFields.get 0) (whole.get 5) (whole.get 0) parameter time inside

end ReflectedConnectors

section FilledInventory

variable (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
  (sideFields : Sides (realization := realization) face expressions base)
  (cornerFields : Corners (realization := realization) face expressions base)
  (denominatorFloor determinantFloor upper : Rational)
  (actual : Entries face expressions base sideFields cornerFields denominatorFloor determinantFloor upper)

/-- The target-parameter mesh views keep every same original coherent occurrence's filled path bank. -/
@[expose] def EntryMeshComparisons (parameter : Rational) : Type _ :=
  DependentVector fun index => Comparisons (actual.get index).2.filled.originalPaths parameter

variable {parameter : Rational} (positive : 0 < parameter)
  (compared : WholeComparisons face expressions base sideFields cornerFields
    (entryWholes face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper actual) parameter)

/-- Actual triangle fillings identify their complete physical and base-reference lifted words at the supplied parameter.

Each occurrence supplies its same coherent original preparation, mesh,
side decomposition, codes, slots and whole-side scans. Original face
incidence and the two genuine clearing factors derive every whole
reflected connector match. The original finite filling theorem then
cancels these connectors without a proposed winding or turn premise.
-/
theorem entry_boundary_turns
    (supplied : EntryMeshComparisons face expressions base sideFields cornerFields
      denominatorFloor determinantFloor upper actual parameter)
    (backward : Backwards face expressions base sideFields cornerFields
      (entryWholes face expressions base sideFields cornerFields
        denominatorFloor determinantFloor upper actual) compared)
    (box : Box) (baseInside : box.Contains base)
    (verticesInside : ∀ position : Fin 3, box.Contains (point (inputs := inputs) face position))
    (bounds : Grid.Jacobian.Bounds expressions box determinantFloor upper) :
    Lifted.sum positive (fun index => ((compared.get index).get 1).traversal.turn) word =
      Lifted.sum positive (fun index => ((compared.get index).get 3).traversal.turn) word ∧
    ∀ index,
      (((entryWholes face expressions base sideFields cornerFields
        denominatorFloor determinantFloor upper actual).get
          (successor index)).edges 0).doubledWinding =
      -(((entryWholes face expressions base sideFields cornerFields
        denominatorFloor determinantFloor upper actual).get index).edges 2).doubledWinding := by
  let whole := entryWholes face expressions base sideFields cornerFields
    denominatorFloor determinantFloor upper actual
  have interval (index : Fin 6) (boundary : Fin 4) :
      ((compared.get index).get boundary).interval.lower = 0 ∧
        ((compared.get index).get boundary).interval.upper = 1 :=
    ⟨((compared.get index).get boundary).start_eq.trans ((whole.get index).unit boundary).1,
      ((compared.get index).get boundary).stop_eq.trans ((whole.get index).unit boundary).2⟩
  have geometric (index : Fin 6) (time : Rational)
      (inside : ((compared.get (successor index)).get 0).interval.Contains time) :=
    reflected face expressions base sideFields cornerFields determinantFloor upper whole box baseInside
      verticesInside bounds parameter index time
      ⟨(interval (successor index) 0).1.symm.trans_le inside.1,
        inside.2.trans_eq (interval (successor index) 0).2⟩
  apply Grid.Filled.closed_connector_sum positive word (fun _ => Box.unit)
    (fun index => coordinates face expressions base sideFields cornerFields index 0)
    (fun index => coordinates face expressions base sideFields cornerFields index 1)
    (horizontalBounds face expressions base sideFields cornerFields)
    (verticalBounds face expressions base sideFields cornerFields)
    (floor (realization := realization) face denominatorFloor determinantFloor upper)
    (fun index => (actual.get index).1.val)
    (fun index => (actual.get index).2.filled) supplied.get
    (fun _ => Normalization.unit_proper) (fun index => (actual.get index).1.property)
    (fun index => (actual.get index).2.decomposed.val) (fun index => (actual.get index).2.decomposed.property)
    (fun index => (actual.get index).2.coded.val) (fun index => (actual.get index).2.coded.property)
    (fun index => (actual.get index).2.slots.val)
    (fun index boundary => Grid.FilledBoundary.selected (actual.get index).1.val
      Normalization.unit_proper (actual.get index).1.property (actual.get index).2 boundary)
    (fun index => (whole.get index).edges 0) (fun index => (whole.get index).edges 1)
    (fun index => (whole.get index).edges 2) (fun index => (whole.get index).edges 3)
    (fun index => (compared.get index).get 0) (fun index => (compared.get index).get 1)
    (fun index => (compared.get index).get 2) (fun index => (compared.get index).get 3)
    backward.val.get
    (fun index => (whole.get index).unit 0) (fun index => (whole.get index).unit 1)
    (fun index => (whole.get index).unit 2) (fun index => (whole.get index).unit 3)
    (fun index time => whole_value (whole.get index) parameter 0 time)
    (fun index time => whole_value (whole.get index) parameter 1 time)
    (fun index time => whole_value (whole.get index) parameter 2 time)
    (fun index time => by
      change Path.value ((whole.get index).edges 3) parameter time = _
      have parameters := Grid.WholeSides.unit_parameters
      rewrite [whole_value, parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2]
      exact congrArg (fun point : Canonical =>
        let image := Grid.image (coordinates face expressions base sideFields cornerFields index 0)
          (coordinates face expressions base sideFields cornerFields index 1) point
        (⟨image.x, image.y⟩ : Pair Rational parameter))
        (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))
    backward.property successor successor_order (fun _ => 1)
    (ratio face expressions base sideFields cornerFields)
    (fun index => by
      rewrite [(interval (successor index) 0).1, (interval index 2).2]
      decide)
    (fun index => by
      rewrite [(interval (successor index) 0).2, (interval index 2).1]
      decide)
    (fun index time inside => (geometric index time inside).1)
    (fun index time inside => (geometric index time inside).2)

end FilledInventory

section BaseCalibration

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {parameter : Rational}

/-- The same two consecutive original face rays have genuine positive exterior orientation. -/
private theorem exterior_orientation (face : Fin faceCount) (position : Fin 3) :
    0 < Point.Determinant.positionDeterminant (ray (realization := realization) face position)
      (ray (realization := realization) face (Corner.nextPosition position)) := by
  have original := (realization.face face).triangle.edge_orientation (Corner.nextPosition position)
  rewrite [(realization.face face).next_rightVector position] at original
  exact original.trans_eq (by dsimp only [ray, Point.Determinant.positionDeterminant, opposite]; ring1)

/-- The original constant-base corner restriction retains one actual denominator throughout its whole edge. -/
private theorem corner_base_denominator {expressions : RationalMap.Expressions map}
    {base vertex : Canonical} {left right : Point Rational}
    (actual : Grid.Jacobian.Corner expressions base vertex left right) (time : Rational) :
    actual.source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) =
      actual.source.denominator.eval (environment (⟨0, 0⟩ : Point Rational)) := by
  have points (amount : Rational) : actual.points.eval (⟨0, amount⟩ : Point Rational) =
      (⟨base.re, base.im⟩ : Point Rational) := by
    rewrite [actual.points_original, RationalMap.Contraction.eval base vertex vertex (⟨0, amount⟩ : Canonical),
      RationalMap.Contraction.initial]
    rfl
  rewrite [actual.denominator_value (⟨0, time⟩ : Canonical),
    actual.denominator_value (⟨0, 0⟩ : Canonical), points, points]
  rfl

/-- The following original dissection corner has its actual outgoing-to-opposite-previous metric sector. -/
private theorem following_sector {index : Fin faceCount} {data : FaceData}
    (face : Purelib.Geometry.Surfaces.Triangulation.Face owner index data) (position : Fin 3)
    (leftNonzero : face.triangle.edgeVectorAt (Corner.nextPosition position) ≠ ⟨0, 0⟩)
    (rightNonzero : opposite (face.triangle.edgeVectorAt position) ≠ ⟨0, 0⟩) :
    Lifted.positiveTurn face.positive.2
      (data.form.direction face.positive (face.triangle.edgeVectorAt (Corner.nextPosition position))
        (opposite (face.triangle.edgeVectorAt position)) leftNonzero rightNonzero) =
      face.cornerTurn (Corner.nextPosition position) := by
  apply Lifted.ext
  · apply Direction.ext
    have original := congrArg Direction.value ((face.direction_eq (Corner.nextPosition position)).trans
      (face.triangle.directionAt_eq face.positive (Corner.nextPosition position)))
    change Direction.normalizedPair
      (data.form.turn (face.triangle.edgeVectorAt (Corner.nextPosition position))
        (opposite (face.triangle.edgeVectorAt position))) = (face.directions (Corner.nextPosition position)).value
    exact (congrArg (fun vector => Direction.normalizedPair
      (data.form.turn (face.triangle.edgeVectorAt (Corner.nextPosition position)) vector))
      (face.next_rightVector position).symm).trans original.symm
  · rfl

/-- The original exterior base scan is the half-turn complement of the same following retained metric corner.

The original point/ray maps make its clearing constant on the base edge.
Its genuine affine coefficient and positive sector laws derive the full
lift. The supplied frame identifies the actual cached base Jacobian;
neither a corner turn nor a winding value is supplied as an assumption.
-/
theorem base_corner_turn (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (expressions : RationalMap.Expressions map) (base : Canonical) (position : Fin 3)
    (actual : CornerField (realization := realization) face expressions base position)
    {axis : Point Rational}
    (frame : Gram.Frame (inputs face).form (common.maps.get face) axis)
    (matrixOriginal : frame.map.matrix = Matrix.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (original : edge = Grid.segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn common.positive)
      (common.corner ⟨face, Corner.nextPosition position⟩).inverse := by
  let left := ray (realization := realization) face position
  let right := ray (realization := realization) face (Corner.nextPosition position)
  let factor := actual.source.denominator.eval (environment (⟨0, 0⟩ : Point Rational)) ^ 2
  have points : actual.points.eval (⟨0, 0⟩ : Point Rational) = (⟨base.re, base.im⟩ : Point Rational) := by
    rewrite [actual.points_original, RationalMap.Contraction.eval base
      (point (inputs := inputs) face (Corner.nextPosition position))
      (point (inputs := inputs) face (Corner.nextPosition position)) (⟨0, 0⟩ : Canonical),
      RationalMap.Contraction.initial]
    rfl
  have factorPositive : 0 < factor := actual.denominator_positive ⟨0, 0⟩ (points.symm ▸ defined)
  have unit := Grid.segment_unit (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩
  have start := (congrArg PolynomialEdge.start original).trans unit.1
  have stop := (congrArg PolynomialEdge.stop original).trans unit.2
  have value (time : Rational) : Path.value edge parameter time =
      let first := transform frame.map.matrix left
      let last := transform frame.map.matrix right
      Pair.scale factor ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
    have source := Grid.segment_value (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ time
    have parameterPoint : Purelib.Geometry.Rational.Affine.line (⟨0, 0⟩ : Canonical)
        (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
      apply Canonical.ext
      · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
        ring1
      · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
        ring1
    rewrite [parameterPoint, actual.initial_image frame.map.matrix matrixOriginal defined time,
      corner_base_denominator actual time] at source
    exact (congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter))
      ((congrArg (fun selected => Path.value selected (1 : Rational) time) original).trans source))
  have nonzero := ray_nonzero (realization := realization) face position
  have nextNonzero := ray_nonzero (realization := realization) face (Corner.nextPosition position)
  have opposed : opposite left ≠ ⟨0, 0⟩ := by
    intro zero
    apply nonzero
    have actual := congrArg opposite zero
    exact (Point.Vector.opposite_opposite left).symm.trans actual
  have oriented := exterior_orientation (realization := realization) face position
  have reading := Gram.Frame.affine_turn (realization.face face).positive common.positive
    (common.factor_positive face) frame left right nonzero nextNonzero oriented
    factor factorPositive comparison start stop value
  have half := (inputs face).form.positiveTurn_half (realization.face face).positive
    left right nonzero nextNonzero opposed oriented
  have transported := congrArg
    (Lifted.transport (common.maps.get face) (common.factor_positive face) common.positive) half
  rewrite [Lifted.transport_compose, Lifted.transport_halfTurn] at transported
  have following : Lifted.transport (common.maps.get face) (common.factor_positive face) common.positive
      (Lifted.positiveTurn (realization.face face).positive.2
        ((inputs face).form.direction (realization.face face).positive right (opposite left) nextNonzero opposed)) =
        common.corner ⟨face, Corner.nextPosition position⟩ :=
    congrArg (Lifted.transport (common.maps.get face) (common.factor_positive face) common.positive)
      (following_sector (realization.face face) position nextNonzero opposed)
  have composition : Lifted.compose comparison.traversal.turn
      (common.corner ⟨face, Corner.nextPosition position⟩) = Lifted.halfTurn common.positive :=
    (congrArg₂ Lifted.compose reading following.symm).trans transported
  have retained := congrArg (fun turn => Lifted.compose turn
    (common.corner ⟨face, Corner.nextPosition position⟩).inverse) composition
  rewrite [Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero] at retained
  exact retained

/-- The original side's whole base scan has zero turn from its genuine fixed frame ray and positive clearing.

The same contraction/composition/source caches supply every polynomial
value and denominator exclusion. The supplied original comparison keeps
its whole cover and endpoint phases; endpoint equality alone is not used
to infer its lift and no replacement scan is constructed.
-/
theorem base_side_turn (face : Fin faceCount) (expressions : RationalMap.Expressions map) (base : Canonical)
    (position : Fin 3) (actual : SideField (realization := realization) face expressions base position)
    (matrix : Matrix.Invertible Rational)
    (matrixOriginal : matrix.matrix = Matrix.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (original : edge = Grid.segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive := by
  let imageRay := transform matrix.matrix (ray (realization := realization) face position)
  let factor (time : Rational) :=
    actual.source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2
  have positive (time : Rational) : 0 < factor time := by
    apply actual.scale_positive (⟨0, time⟩ : Canonical)
    rewrite [RationalMap.Contraction.initial]
    exact defined
  apply comparison.turn_of_positive_ray (⟨imageRay.x, imageRay.y⟩ : Pair Rational parameter) factor
    (fun time _inside => positive time)
  intro time _inside
  have actualImage := Grid.Jacobian.base_image expressions base
    (point (inputs := inputs) face position) (point (inputs := inputs) face (Corner.nextPosition position))
    (ray (realization := realization) face position) actual.direction actual.points actual.composition.1
    actual.direction_original actual.points_original actual.parameterSource actual.composition.2
    actual.source actual.coordinates actual.coordinates_original matrix.matrix matrixOriginal defined time
  have value := Grid.segment_value (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ time
  have parameterPoint : Purelib.Geometry.Rational.Affine.line (⟨0, 0⟩ : Canonical)
      (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
      ring1
    · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
      ring1
  rewrite [parameterPoint, actualImage] at value
  exact congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter))
    ((congrArg (fun selected => Path.value selected (1 : Rational) time) original).trans value)

/-- The complete original triangle base word has one full lift in the actual supplied common parameter.

The same original side and exterior fields, whole polynomial edges and
independent comparison banks remain supplied. Actual base-Jacobian/frame
identity derives their whole path readings; genuine triangle incidence
and the retained dissection half-turn determine their ordered full turn.
Positive determinant alone is not used as an interpolation assumption.
-/
theorem base_reference_turn (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (expressions : RationalMap.Expressions map) (base : Canonical)
    (sides : Sides (realization := realization) face expressions base)
    (corners : Corners (realization := realization) face expressions base)
    (whole : WholeBoundaries face expressions base sides corners)
    (compared : WholeComparisons face expressions base sides corners whole parameter)
    {axis : Point Rational}
    (frame : Gram.Frame (inputs face).form (common.maps.get face) axis)
    (matrixOriginal : frame.map.matrix = Matrix.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational)) :
    Lifted.sum common.positive (fun index => ((compared.get index).get 3).traversal.turn) word =
      Lifted.fullTurn common.positive := by
  have raw (index : Fin 6) : (whole.get index).edges 3 = Grid.segment
      (coordinates face expressions base sides corners index 0)
      (coordinates face expressions base sides corners index 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
    have original := (whole.get index).original 3
    have parameters := Grid.WholeSides.unit_parameters
    rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at original
    exact original
  have firstSide := base_side_turn face expressions base 0 (sides.get 0) frame.map
    matrixOriginal defined ((compared.get 0).get 3) (raw 0)
  have middleSide := base_side_turn face expressions base 1 (sides.get 1) frame.map
    matrixOriginal defined ((compared.get 2).get 3) (raw 2)
  have lastSide := base_side_turn face expressions base 2 (sides.get 2) frame.map
    matrixOriginal defined ((compared.get 4).get 3) (raw 4)
  have firstCorner := base_corner_turn common face expressions base 0 (corners.get 0) frame
    matrixOriginal defined ((compared.get 1).get 3) (raw 1)
  have middleCorner := base_corner_turn common face expressions base 1 (corners.get 1) frame
    matrixOriginal defined ((compared.get 3).get 3) (raw 3)
  have lastCorner := base_corner_turn common face expressions base 2 (corners.get 2) frame
    matrixOriginal defined ((compared.get 5).get 3) (raw 5)
  have cyclic : Lifted.compose
      (Lifted.compose (common.corner ⟨face, 1⟩) (common.corner ⟨face, 2⟩)) (common.corner ⟨face, 0⟩) =
        Lifted.halfTurn common.positive :=
    (Lifted.compose_comm (Lifted.compose (common.corner ⟨face, 1⟩) (common.corner ⟨face, 2⟩))
      (common.corner ⟨face, 0⟩)).trans
        ((Lifted.compose_assoc (common.corner ⟨face, 0⟩) (common.corner ⟨face, 1⟩)
          (common.corner ⟨face, 2⟩)).symm.trans (common.face_halfTurn face))
  change Lifted.compose ((compared.get 0).get 3).traversal.turn
    (Lifted.compose ((compared.get 1).get 3).traversal.turn
      (Lifted.compose ((compared.get 2).get 3).traversal.turn
        (Lifted.compose ((compared.get 3).get 3).traversal.turn
          (Lifted.compose ((compared.get 4).get 3).traversal.turn
            (Lifted.compose ((compared.get 5).get 3).traversal.turn (Lifted.zero common.positive)))))) = _
  rewrite [firstSide, middleSide, lastSide, firstCorner, middleCorner, lastCorner,
    Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.compose_zero]
  exact Lifted.three_complements common.positive _ _ _ cyclic

end BaseCalibration

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Surfaces.Triangulation (FaceData Realization)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {map : RationalMap} {parameter : Rational}

/-- The same base-Jacobian word has one full lift from its genuine affine-image reference triangle.

Both independent scan banks and all original contraction/corner caches stay
supplied. A positive actual base matrix carries the original face rays to
the retained image dissection. Its own frame and positive target parameter
calibrate the whole word. The old face Gram need not make the Jacobian a
frame, and no matrix interpolation or desired charge is assumed.
-/
theorem base_reference_turn_of_affineImage (positive : 0 < parameter) (face : Fin faceCount)
    (expressions : RationalMap.Expressions map) (base : Canonical)
    (sides : Sides (realization := realization) face expressions base)
    (corners : Corners (realization := realization) face expressions base)
    (whole : WholeBoundaries face expressions base sides corners)
    (compared : WholeComparisons face expressions base sides corners whole parameter)
    (matrix : Matrix2 Rational) (matrixPositive : 0 < matrix.determinant)
    (matrixOriginal : matrix = Matrix2.RationalFunctions.eval
      (environment (⟨base.re, base.im⟩ : Point Rational)) expressions.jacobian)
    (defined : map.Defined (⟨base.re, base.im⟩ : Point Rational))
    (offset : Point Rational) {targetForm : Gram Rational} (targetPositive : targetForm.Positive)
    (image : Dissection targetForm
      (translationPoint offset.x offset.y (transform matrix ((inputs face).points 0)))
      (translationPoint offset.x offset.y (transform matrix ((inputs face).points 1)))
      (translationPoint offset.x offset.y (transform matrix ((inputs face).points 2))))
    {change : Pair.ParameterMap Rational targetForm.determinant parameter}
    (frame : Gram.Frame targetForm change (⟨1, 0⟩ : Point Rational))
    (changePositive : 0 < change.factor) (frameIdentity : frame.map.matrix = Matrix2.identity) :
    Lifted.sum positive (fun index => ((compared.get index).get 3).traversal.turn) word =
      Lifted.fullTurn positive := by
  let original := (realization.face face).triangle
  have imageCorners := Dissection.affineImage_corners original targetForm targetPositive
    matrix offset matrixPositive (some image)
  rewrite (config := {transparency := .default}) [Dissection.affineImage_some] at imageCorners
  have imageLeft (position : Fin 3) : image.edgeVectorAt position =
      transform matrix (ray (realization := realization) face position) := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · exact imageCorners.1
    · exact imageCorners.2.2.1
    · exact imageCorners.2.2.2.2.1
  have imageRight (position : Fin 3) : image.rightVectorAt position =
      transform matrix ((realization.face face).triangle.rightVectorAt position) := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · exact imageCorners.2.1
    · exact imageCorners.2.2.2.1
    · exact imageCorners.2.2.2.2.2
  have incoming (position : Fin 3) : opposite (image.rightVectorAt position) =
      transform matrix (ray (realization := realization) face (Corner.previousPosition position)) := by
    have source := (realization.face face).next_rightVector (Corner.previousPosition position)
    rewrite [Corner.next_previous_position] at source
    have reversed := congrArg opposite source
    rewrite [Point.Vector.opposite_opposite] at reversed
    rewrite [imageRight, ← Point.Vector.transform_opposite, reversed]
    rfl
  let side : Fin 3 → Fin 6 := fun position => Fin.cases 0 (fun rest => Fin.cases 2 (fun _ => 4) rest) position
  let exterior : Fin 3 → Fin 6 := fun position => Fin.cases 5 (fun rest => Fin.cases 1 (fun _ => 3) rest) position
  have raw (index : Fin 6) : (whole.get index).edges 3 = Grid.segment
      (coordinates face expressions base sides corners index 0)
      (coordinates face expressions base sides corners index 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
    have actual := (whole.get index).original 3
    have parameters := Grid.WholeSides.unit_parameters
    rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at actual
    exact actual
  have sideOriginal (position : Fin 3) : (whole.get (side position)).edges 3 =
      Grid.segment ((sides.get position).coordinates 0) ((sides.get position).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · exact raw 0
    · exact raw 2
    · exact raw 4
  have exteriorOriginal (position : Fin 3) : (whole.get (exterior position)).edges 3 =
      Grid.segment ((corners.get (Corner.previousPosition position)).coordinates 0)
        ((corners.get (Corner.previousPosition position)).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
      rfl | rfl | rfl
    · exact raw 5
    · exact raw 1
    · exact raw 3
  have vertical (time : Rational) : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      ⟨0, time⟩ := by
    apply Canonical.ext
    · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
      ring1
    · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
      ring1
  let sideFactor := fun position time =>
    (sides.get position).source.denominator.eval (environment (⟨0, time⟩ : Point Rational)) ^ 2
  let exteriorFactor := fun position =>
    (corners.get (Corner.previousPosition position)).source.denominator.eval
      (environment (⟨0, 0⟩ : Point Rational)) ^ 2
  have sidePositive (position : Fin 3) (time : Rational) : 0 < sideFactor position time := by
    apply (sides.get position).scale_positive (⟨0, time⟩ : Canonical)
    rewrite [RationalMap.Contraction.initial]
    exact defined
  have exteriorPositive (position : Fin 3) : 0 < exteriorFactor position := by
    let actual := corners.get (Corner.previousPosition position)
    have points : actual.points.eval (⟨0, 0⟩ : Point Rational) = (⟨base.re, base.im⟩ : Point Rational) := by
      rewrite [actual.points_original, RationalMap.Contraction.eval base
        (point (inputs := inputs) face (Corner.nextPosition (Corner.previousPosition position)))
        (point (inputs := inputs) face (Corner.nextPosition (Corner.previousPosition position)))
        (⟨0, 0⟩ : Canonical), RationalMap.Contraction.initial]
      rfl
    exact actual.denominator_positive ⟨0, 0⟩ (points.symm ▸ defined)
  have sideValue (position : Fin 3) (time : Rational) :
      Path.value ((whole.get (side position)).edges 3) parameter time =
        let vector := transform frame.map.matrix (image.edgeVectorAt position)
        Pair.scale (sideFactor position time) ⟨vector.x, vector.y⟩ := by
    let actual := sides.get position
    have originalValue := Grid.segment_value (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ time
    rewrite [vertical] at originalValue
    have actualImage := Grid.Jacobian.base_image expressions base
      (point (inputs := inputs) face position) (point (inputs := inputs) face (Corner.nextPosition position))
      (ray (realization := realization) face position) actual.direction actual.points actual.composition.1
      actual.direction_original actual.points_original actual.parameterSource actual.composition.2
      actual.source actual.coordinates actual.coordinates_original matrix matrixOriginal defined time
    rewrite [actualImage] at originalValue
    rewrite [sideOriginal, frameIdentity, Point.Vector.transform_identity, imageLeft]
    exact congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter)) originalValue
  have exteriorValue (position : Fin 3) (time : Rational) :
      Path.value ((whole.get (exterior position)).edges 3) parameter time =
        let first := transform frame.map.matrix (opposite (image.rightVectorAt position))
        let last := transform frame.map.matrix (image.edgeVectorAt position)
        Pair.scale (exteriorFactor position)
          ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
    let actual := corners.get (Corner.previousPosition position)
    have originalValue := Grid.segment_value (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩ time
    rewrite [vertical, actual.initial_image matrix matrixOriginal defined time,
      corner_base_denominator actual time] at originalValue
    rewrite [exteriorOriginal, frameIdentity, Point.Vector.transform_identity, Point.Vector.transform_identity,
      incoming, imageLeft]
    have next := Corner.next_previous_position position
    change Path.value (Grid.segment (actual.coordinates 0) (actual.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩) parameter time = _
    have retained := congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter))
      originalValue
    change _ = Pair.scale (exteriorFactor position)
      ⟨(transform matrix (ray (realization := realization) face (Corner.previousPosition position))).x +
          time * ((transform matrix (ray (realization := realization) face
            (Corner.nextPosition (Corner.previousPosition position)))).x -
            (transform matrix (ray (realization := realization) face (Corner.previousPosition position))).x),
        (transform matrix (ray (realization := realization) face (Corner.previousPosition position))).y +
          time * ((transform matrix (ray (realization := realization) face
            (Corner.nextPosition (Corner.previousPosition position)))).y -
            (transform matrix (ray (realization := realization) face (Corner.previousPosition position))).y)⟩
      at retained
    let first := transform matrix (ray (realization := realization) face (Corner.previousPosition position))
    have changed := congrArg (fun last : Point Rational => Pair.scale (exteriorFactor position)
      (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Pair Rational parameter))
      (congrArg (transform matrix) (congrArg (ray (realization := realization) face) next))
    exact retained.trans changed
  have calibrated := image.reference_scan_sum_of_parameter targetPositive positive frame changePositive
    (fun index => (compared.get index).get 3) side exterior (fun index => (whole.get index).unit 3)
    sideFactor exteriorFactor (fun position time _ => sidePositive position time) exteriorPositive
    sideValue exteriorValue
  exact calibrated

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

end
