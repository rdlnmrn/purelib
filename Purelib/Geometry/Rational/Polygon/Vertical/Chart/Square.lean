module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart
public import Purelib.Geometry.Rational.Polygon.Vertical.Separation
public import Purelib.Geometry.Surfaces.Atlas.Partition
public import Purelib.Geometry.Triangles.BarycentricSquare.Segment
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Regular rational square cells of the original generated polygon faces -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement scale transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas
open Purelib.Geometry.Triangles
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The original face position and one of its three original barycentric vertex positions. -/
abbrev SquareCell (triangles : Triangles saved) := Fin triangles.faces.length × Fin 3

/-- Enumerate the three largest-weight cells under each exact original face index. -/
@[expose] def squareCells (triangles : Triangles saved) : List (SquareCell triangles) :=
  (List.ofFn fun face : Fin triangles.faces.length => face).flatMap
    (fun face => (List.ofFn fun vertex : Fin 3 => vertex).map (fun vertex => (face, vertex)))

/-- Every original face and vertex pair occurs in the exact generated cell inventory. -/
theorem mem_squareCells (triangles : Triangles saved) (cell : SquareCell triangles) :
    cell ∈ squareCells triangles := by
  obtain ⟨face, vertex⟩ := cell
  exact Flatten.mem_flatMap.mpr ⟨face, OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩,
    Map.mem_map.mpr ⟨vertex, OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩, rfl⟩⟩

/-- Original face and vertex indices occur once in the generated square inventory. -/
theorem squareCells_nodup (triangles : Triangles saved) : (squareCells triangles).Nodup :=
  Cartesian.productList_nodup _ _
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

/-- The original affine chart consumes the respective normalized rational square. -/
def squareMap (surface : triangles.Surface) (cell : SquareCell triangles) : RationalMap :=
  (surface.facePosition cell.1).compose (BarycentricSquare.vertexMap cell.2)

/-- The exact physical image of the original unit-box cell. -/
@[expose] def squareImage (surface : triangles.Surface) (cell : SquareCell triangles) (physical : Point Rational) :
    Prop :=
  ∃ native, BarycentricSquare.Domain native ∧ (surface.squareMap cell).eval native = physical

/-- Its original rational coordinate expression is defined on the entire closed square. -/
theorem squareMap_defined (surface : triangles.Surface) (cell : SquareCell triangles) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) : (surface.squareMap cell).Defined point :=
  RationalMap.compose_defined _ _ _ (BarycentricSquare.vertexMap_defined _ _ inside)
    (surface.face_maps_defined cell.1 ((BarycentricSquare.vertexMap cell.2).eval point)).1

/-- The original literal physical chart coordinates have denominator at least one on the closed square. -/
theorem squareMap_coordinate_denominator (surface : triangles.Surface) (cell : SquareCell triangles)
    (point : Point Rational) (inside : BarycentricSquare.Domain point) (coordinate : Fin 2) :
    1 ≤ (environment (surface.squareMap cell) coordinate).denominator.eval (environment point) := by
  rw [squareMap, RationalMap.coordinate_compose]
  have outer :
      (environment (surface.facePosition cell.1) coordinate).denominator.eval
        (fun index => (environment (BarycentricSquare.vertexMap cell.2) index).eval (environment point)) = 1 := by
    rw [facePosition_denominator, Sparse.eval_constant]
  exact outer.symm.trans_le (RationalFunction.compose_denominator_lower _ _ _
    (BarycentricSquare.vertexMap_coordinate_denominator cell.2 point inside)
    ((by decide : (0 : Rational) ≤ 1).trans_eq outer.symm))

/-- Physical polygon sides retain the native endpoint normalizers and the exact Jacobian motion.

Any segment whose displayed native points belong to the original closed
square uses the same positive rational weights. The output is the actual
original physical chart, including its oriented Jacobian.
-/
theorem squareSegment (surface : triangles.Surface) (cell : SquareCell triangles)
    (expressions : RationalMap.Expressions (surface.squareMap cell))
    (first last : Point Rational) (time : Rational)
    (firstMember : BarycentricSquare.Domain first) (lastMember : BarycentricSquare.Domain last)
    (nativeMember : BarycentricSquare.Domain (affineCombination (1 - time) first time last)) :
    let native := affineCombination (1 - time) first time last
    let a := BarycentricSquare.normalizer first
    let b := BarycentricSquare.normalizer last
    let normal := (1 - time) * a + time * b
    let chart := surface.squareMap cell
    chart.eval native =
      scale normal⁻¹ (affineCombination ((1 - time) * a) (chart.eval first)
        (time * b) (chart.eval last)) ∧
    transform (Matrix.RationalFunctions.eval (environment native) expressions.jacobian) (displacement first last) =
      scale (a * b / (normal * normal)) (displacement (chart.eval first) (chart.eval last)) := by
  let native := affineCombination (1 - time) first time last
  have defined :
      (1 - time) * BarycentricSquare.normalizer first + time * BarycentricSquare.normalizer last ≠ 0 := by
    rw [← BarycentricSquare.normalizer_affine first last time]
    exact ((show 0 < (1 : Rational) by decide).trans_le
      (BarycentricSquare.map_denominator_bounds native nativeMember).1).ne'
  obtain ⟨matrix, offset, affine⟩ := surface.facePosition_affine cell.1
  let inner := BarycentricSquare.vertexMap cell.2
  let original := RationalMap.Expressions.ofMap inner
  have selected := BarycentricSquare.vertexMap_segment cell.2 original first last time
    firstMember lastMember nativeMember
  exact BarycentricSquare.segment_postcompose_affine matrix offset affine original expressions first last time
    (BarycentricSquare.vertexMap_defined _ _ firstMember) (BarycentricSquare.vertexMap_defined _ _ lastMember)
    (BarycentricSquare.vertexMap_defined _ _ nativeMember) defined selected.1 selected.2

/-- The square evaluates the original face map at the selected native triangular coordinates. -/
theorem squareMap_eval (surface : triangles.Surface) (cell : SquareCell triangles) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) :
    (surface.squareMap cell).eval point =
      (surface.facePosition cell.1).eval ((BarycentricSquare.vertexMap cell.2).eval point) :=
  RationalMap.compose_eval _ _ _ (BarycentricSquare.vertexMap_defined _ _ inside)
    (surface.face_maps_defined cell.1 ((BarycentricSquare.vertexMap cell.2).eval point)).1

/-- Evaluate the original square image with its exact barycentric normalizer and original affine face. -/
@[noinline] def squarePoint (surface : triangles.Surface) (cell : SquareCell triangles)
    (point : Point Rational) : Point Rational :=
  let q := BarycentricSquare.normalizer point
  (surface.facePosition cell.1).eval
    (BarycentricSquare.atVertex (BarycentricSquare.reverseVertex cell.2) ⟨point.x / q, point.y / q⟩)

/-- The direct barycentric evaluation reads the same actual literal chart on its original closed square. -/
theorem squarePoint_eq (surface : triangles.Surface) (cell : SquareCell triangles) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) :
    surface.squarePoint cell point = (surface.squareMap cell).eval point := by
  unfold squarePoint
  rw [surface.squareMap_eval cell point inside, BarycentricSquare.vertexMap_eval cell.2 point inside,
    BarycentricSquare.map_eval]
  rfl

/-- The three original square cells give exact effective coverage without a caller-supplied partition proof. -/
def squareCoverage (surface : triangles.Surface) :
    CellCoverage (fun (_ : Fin triangles.faces.length) point => point)
      (fun face => faceContains (triangles.faces[face.val]'face.isLt))
      Prod.fst (fun _ => Box.unit) surface.squareMap (squareCells triangles) := by
  intro face physical inside
  let native := (surface.faceCoordinates face).eval physical
  have nativeInside : UnitTriangle native := (surface.faceChart face).coordinates_mem physical inside
  let selected := BarycentricSquare.choose native nativeInside
  let cell : SquareCell triangles := (face, selected.val)
  let parameter := (BarycentricSquare.vertexInverse cell.2).eval native
  have nativeChart := BarycentricSquare.vertexChart cell.2
  have parameterInside := nativeChart.coordinates_mem native selected.property
  have nativeImage := nativeChart.position_coordinates native selected.property
  exact ⟨cell, parameter, mem_squareCells _ _, rfl, parameterInside,
    surface.squareMap_defined cell parameter parameterInside,
    (surface.squareMap_eval cell parameter parameterInside).trans
      ((congrArg (surface.facePosition face).eval nativeImage).trans
        ((surface.faceChart face).position_coordinates physical inside))⟩

/-- Every actual square image stays in the same original physical triangle. -/
theorem squareImages (surface : triangles.Surface) :
    CellImages (fun (_ : Fin triangles.faces.length) point => point)
      (fun face => faceContains (triangles.faces[face.val]'face.isLt))
      Prod.fst (fun _ => Box.unit) surface.squareMap (squareCells triangles) := by
  intro cell _ parameter inside
  let native := (BarycentricSquare.vertexMap cell.2).eval parameter
  have original : UnitTriangle native := BarycentricSquare.vertexMap_triangle cell.2 parameter inside
  refine ⟨surface.squareMap_defined cell parameter inside, ?_⟩
  have image := (surface.faceChart cell.1).image_mem native original
  exact (surface.squareMap_eval cell parameter inside).symm ▸ image

/-- Each actual square is injective on its entire closed box, so its open-box cell parameters are unique. -/
theorem squareInjective (surface : triangles.Surface) :
    CellInjective (fun (_ : Fin triangles.faces.length) point => point)
      Prod.fst (fun _ => Box.unit) surface.squareMap (squareCells triangles) := by
  intro cell _ first last firstInside _ lastInside _ equal
  let vertexChart := BarycentricSquare.vertexChart cell.2
  have firstDomain : BarycentricSquare.Domain first := ⟨firstInside.1.le, firstInside.2.1.le,
    firstInside.2.2.1.le, firstInside.2.2.2.le⟩
  have lastDomain : BarycentricSquare.Domain last := ⟨lastInside.1.le, lastInside.2.1.le,
    lastInside.2.2.1.le, lastInside.2.2.2.le⟩
  have firstRead := surface.squareMap_eval cell first firstDomain
  have lastRead := surface.squareMap_eval cell last lastDomain
  have nativeEqualPoint := firstRead.symm.trans (equal.trans lastRead)
  let chart := surface.faceChart cell.1
  have firstRecovered := chart.coordinates_position
    ((BarycentricSquare.vertexMap cell.2).eval first) (BarycentricSquare.vertexMap_triangle cell.2 first firstDomain)
  have lastRecovered := chart.coordinates_position
    ((BarycentricSquare.vertexMap cell.2).eval last) (BarycentricSquare.vertexMap_triangle cell.2 last lastDomain)
  have nativeEqual := firstRecovered.symm.trans
    ((congrArg (surface.faceCoordinates cell.1).eval nativeEqualPoint).trans lastRecovered)
  exact vertexChart.coordinates_unique firstDomain lastDomain nativeEqual

/-- Every physical square determinant is the original face area times the barycentric chart determinant. -/
theorem squareDeterminant_eq (surface : triangles.Surface) (cell : SquareCell triangles)
    (expressions : RationalMap.Expressions (surface.squareMap cell)) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) :
    expressions.determinant.eval (environment point) = signedArea (triangles.faces[cell.1.val]'cell.1.isLt) *
      (RationalMap.Expressions.ofMap BarycentricSquare.map).determinant.eval (environment point) := by
  let outer := RationalMap.Expressions.ofMap (surface.facePosition cell.1)
  let inner := RationalMap.Expressions.ofMap (BarycentricSquare.vertexMap cell.2)
  rewrite [RationalMap.Expressions.determinant_compose outer inner expressions point
    (BarycentricSquare.vertexMap_defined _ _ inside) (surface.face_maps_defined cell.1 _).1,
    surface.face_determinant cell.1 outer, BarycentricSquare.vertexMap_determinant_eq _ inner point inside]
  rfl

/-- Every actual square Jacobian is bounded below by its positive original affine area times one over twenty-seven. -/
theorem squareDeterminantFloor (surface : triangles.Surface) (cell : SquareCell triangles)
    (expressions : RationalMap.Expressions (surface.squareMap cell)) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) :
    signedArea (triangles.faces[cell.1.val]'cell.1.isLt) * (1 / 27) ≤
      expressions.determinant.eval (environment point) := by
  rw [surface.squareDeterminant_eq cell expressions point inside]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (BarycentricSquare.determinant_floor _ point inside) (surface.positive cell.1).le

/-- Each positive chart Jacobian is bounded by its original affine double area. -/
theorem squareDeterminantUpper (surface : triangles.Surface) (cell : SquareCell triangles)
    (expressions : RationalMap.Expressions (surface.squareMap cell)) (point : Point Rational)
    (inside : BarycentricSquare.Domain point) :
    expressions.determinant.eval (environment point) ≤ signedArea (triangles.faces[cell.1.val]'cell.1.isLt) := by
  rw [surface.squareDeterminant_eq cell expressions point inside]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (BarycentricSquare.determinant_upper _ point inside) (surface.positive cell.1).le).trans_eq
    (Purelib.Data.Rat.Fraction.Field.mul_one_direct _)

/-- Distinct original square cells of a single triangle have disjoint strict-box images. -/
theorem squareDisjoint (surface : triangles.Surface) :
    CellDisjoint (fun (_ : Fin triangles.faces.length) point => point)
      Prod.fst (fun _ => Box.unit) surface.squareMap (squareCells triangles) := by
  rintro ⟨firstFace, firstVertex⟩ _ ⟨lastFace, lastVertex⟩ _ different faceEqual
  change firstFace = lastFace at faceEqual
  cases faceEqual
  intro first firstOpen _ last lastOpen _ equal
  have firstDomain : BarycentricSquare.StrictDomain first := firstOpen
  have lastDomain : BarycentricSquare.StrictDomain last := lastOpen
  let firstNative := (BarycentricSquare.vertexMap firstVertex).eval first
  let lastNative := (BarycentricSquare.vertexMap lastVertex).eval last
  have firstPhysical := surface.squareMap_eval (firstFace, firstVertex) first firstDomain.closed
  have lastPhysical := surface.squareMap_eval (firstFace, lastVertex) last lastDomain.closed
  have nativeEqual : firstNative = lastNative := (surface.faceChart firstFace).coordinates_unique
    (BarycentricSquare.vertexMap_triangle _ _ firstDomain.closed)
    (BarycentricSquare.vertexMap_triangle _ _ lastDomain.closed)
    (firstPhysical.symm.trans (equal.trans lastPhysical))
  have firstStrict : BarycentricSquare.StrictRegion (BarycentricSquare.atVertex firstVertex firstNative) :=
    BarycentricSquare.vertexMap_strict _ _ firstDomain
  have lastStrict : BarycentricSquare.StrictRegion (BarycentricSquare.atVertex lastVertex firstNative) :=
    nativeEqual.symm ▸ BarycentricSquare.vertexMap_strict _ _ lastDomain
  exact different (congrArg (Prod.mk firstFace)
    (BarycentricSquare.strict_region_unique firstNative _ _ firstStrict lastStrict))

/-- An open-box point maps to an original strict interior point of its actual generated face. -/
def squareInterior (surface : triangles.Surface) (cell : SquareCell triangles) (point : Point Rational)
    (inside : BarycentricSquare.StrictDomain point) :
    faceInterior (triangles.faces[cell.1.val]'cell.1.isLt) :=
  let native := (BarycentricSquare.vertexMap cell.2).eval point
  have positive := BarycentricSquare.vertexMap_positiveWeights cell.2 point inside
  ⟨⟨BarycentricSquare.first native, positive.1⟩, ⟨native.x, positive.2.1⟩, ⟨native.y, positive.2.2⟩,
    by unfold BarycentricSquare.first; ring1, (surface.squareMap cell).eval point,
    (surface.squareMap_eval cell point inside.closed).trans (surface.face_position_weights cell.1 native)⟩

/-- Distinct original planar faces have disjoint strict square cell images by the polygon's own check. -/
theorem squareFacesDisjoint (surface : triangles.Surface) (disjoint : triangles.Disjoint) :
    CellFacesDisjoint (fun (_ : Fin triangles.faces.length) point => point)
      Prod.fst (fun _ => Box.unit) surface.squareMap (squareCells triangles) := by
  intro first _ last _ different firstPoint firstOpen _ lastPoint lastOpen _
  exact disjoint first.1 last.1 different (surface.squareInterior first firstPoint firstOpen)
    (surface.squareInterior last lastPoint lastOpen)

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
