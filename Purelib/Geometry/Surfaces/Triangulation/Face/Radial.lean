module

public import Purelib.Geometry.Surfaces.Atlas.Coverage

public import Purelib.Data.List.Search
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Geometry.Rational.Box.Square.Centered

public import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.InteriorPoint

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Triangles.Radial
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Tactic.Ring

/-!
# Original face coordinates through retained radial triangle maps

The original FaceData supplies its ordered edge columns and nonzero area.
The affine forward/inverse maps and their derivative banks are supplied
original caches. Genuine radial coverage and determinant readbacks retain
the collapsed edge without constructing inverse-Jacobian data there.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite displacement)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Polygon

/-- Construct the original affine edge-column matrix from the same face data and actual nonzero area. -/
@[expose] def matrix (data : FaceData) (nonzero : data.area ≠ 0) : Matrix.Invertible Rational :=
  let points := data.points
  let first := displacement (points 0) (points 1)
  let second := displacement (points 0) (points 2)
  let value : Matrix Rational := ⟨first.x, second.x, first.y, second.y⟩
  let same : value.determinant = data.area := by
    dsimp only [value, first, second, points, Matrix.determinant,
      FaceData.area, Plane.Point.Determinant.positionDeterminant]
  ⟨value, same ▸ nonzero⟩

/-- The original retained matrix contains exactly the same FaceData edge columns. -/
theorem matrix_value (data : FaceData) (nonzero : data.area ≠ 0) : (matrix data nonzero).matrix =
    let first := displacement (data.points 0) (data.points 1)
    let second := displacement (data.points 0) (data.points 2)
    ⟨first.x, second.x, first.y, second.y⟩ := rfl

/-- The actual matrix determinant reads the same original FaceData oriented area. -/
theorem matrix_determinant (data : FaceData) (nonzero : data.area ≠ 0) :
    (matrix data nonzero).matrix.determinant = data.area := rfl

variable (data : FaceData) {nonzero : data.area ≠ 0} {originalMatrix : Matrix.Invertible Rational}
variable (matrixOriginal : originalMatrix = matrix data nonzero)
variable {linear inverse map : RationalMap}
variable (linearOriginal : linear = RationalMap.Affine.ofMatrix originalMatrix.matrix (data.points 0))
variable (inverseOriginal : inverse = RationalMap.Affine.ofMatrix originalMatrix.inverse.matrix
  (transform originalMatrix.inverse.matrix (opposite (data.points 0))))
variable (mapOriginal : map = Triangles.Radial.ofAffine linear)

include matrixOriginal linearOriginal in
/-- The supplied original affine map reads the same three original ordered FaceData vertices. -/
theorem vertices : linear.eval ⟨0, 0⟩ = data.points 0 ∧
    linear.eval ⟨1, 0⟩ = data.points 1 ∧ linear.eval ⟨0, 1⟩ = data.points 2 := by
  rewrite [linearOriginal]
  repeat rewrite [RationalMap.Affine.eval]
  rewrite [matrixOriginal, matrix_value]
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Point.ext <;>
    dsimp only [Point.Affine.translationPoint, transform, displacement] <;> ring1

include linearOriginal mapOriginal in
/-- The same supplied composite map retains its actual denominator domain on the entire parameter plane. -/
theorem defined (point : Point Rational) : map.Defined point := by
  rewrite [mapOriginal]
  exact Triangles.Radial.ofAffine_defined _ point (linearOriginal ▸ RationalMap.Affine.defined _ _ _)

include matrixOriginal linearOriginal mapOriginal in
/-- Genuine original composite partials read scale times the same original FaceData area, including scale zero. -/
theorem determinant (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (point : Point Rational) : partials.determinant.eval point.environment = point.x * data.area := by
  have reading := Triangles.Radial.ofAffine_determinant originalMatrix.matrix (data.points 0)
    linearOriginal linearPartials radialPartials (partials.cast mapOriginal) point
  rewrite [RationalMap.Expressions.cast_determinant, matrixOriginal, matrix_determinant] at reading
  exact reading

include matrixOriginal linearOriginal mapOriginal in
/-- The same original determinant forbids inverse-Jacobian admission on the actual collapsed boundary. -/
theorem collapsed (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (time : Rational) : ¬ partials.Admitted ⟨0, time⟩ := by
  intro admission
  apply admission.2
  have reading := determinant data matrixOriginal linearOriginal mapOriginal
    linearPartials radialPartials partials ⟨0, time⟩
  exact reading.trans (show (0 : Rational) * data.area = 0 by ring1)

include matrixOriginal linearOriginal mapOriginal in
/-- The same original derivative bank admits inverse-Jacobian data wherever its actual radial scale is nonzero. -/
theorem admitted (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (point : Point Rational) (scaleNonzero : point.x ≠ 0) : partials.Admitted point := by
  refine ⟨defined data linearOriginal mapOriginal point, ?_⟩
  rewrite [determinant data matrixOriginal linearOriginal mapOriginal linearPartials radialPartials]
  exact Fraction.Field.mul_ne_zero_direct scaleNonzero nonzero

include matrixOriginal linearOriginal mapOriginal in
/-- Every original unit-square point maps into the same actual closed FaceData triangle. -/
theorem contains (point : Point Rational) (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1)
    (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    Triangles.LiesOnTriangle (map.eval point) (data.points 0) (data.points 1) (data.points 2) := by
  have member := Triangles.Radial.ofAffine_contains originalMatrix.matrix (data.points 0)
    linearOriginal point scaleLower scaleUpper timeLower timeUpper
  rewrite [(vertices data matrixOriginal linearOriginal).1, (vertices data matrixOriginal linearOriginal).2.1,
    (vertices data matrixOriginal linearOriginal).2.2, ← mapOriginal] at member
  exact member

include matrixOriginal linearOriginal inverseOriginal mapOriginal in
/-- The actual original inverse map gives every retained FaceData triangle point a bounded rational square preimage.

The same original face, affine matrix and inverse map remain indices.
The collapsed vertex receives the original Radial coordinate convention;
no inverse-Jacobian cache is built to establish this whole closed coverage.
-/
theorem covers (point : Point Rational)
    (inside : Triangles.LiesOnTriangle point (data.points 0) (data.points 1) (data.points 2)) :
    0 ≤ (Triangles.Radial.affineCoordinates inverse point).x ∧
      (Triangles.Radial.affineCoordinates inverse point).x ≤ 1 ∧
      0 ≤ (Triangles.Radial.affineCoordinates inverse point).y ∧
      (Triangles.Radial.affineCoordinates inverse point).y ≤ 1 ∧
        map.eval (Triangles.Radial.affineCoordinates inverse point) = point := by
  rewrite [← (vertices data matrixOriginal linearOriginal).1,
    ← (vertices data matrixOriginal linearOriginal).2.1, ← (vertices data matrixOriginal linearOriginal).2.2] at inside
  have covered := Triangles.Radial.ofAffine_covers originalMatrix (data.points 0)
    linearOriginal inverseOriginal point inside
  rewrite [mapOriginal]
  exact covered

section Coverage

universe u

variable {Ambient : Type u} {faceCount : Nat}
variable (inputs : Fin faceCount → FaceData) {nonzero : ∀ face, (inputs face).area ≠ 0}
  {matrices : Fin faceCount → Matrix.Invertible Rational}
  (matricesOriginal : ∀ face, matrices face = matrix (inputs face) (nonzero face))
  {linearMaps inverseMaps regionMaps : Fin faceCount → RationalMap}
  (linearMapsOriginal : ∀ face,
    linearMaps face = RationalMap.Affine.ofMatrix (matrices face).matrix ((inputs face).points 0))
  (inverseMapsOriginal : ∀ face, inverseMaps face = RationalMap.Affine.ofMatrix
    (matrices face).inverse.matrix (transform (matrices face).inverse.matrix (opposite ((inputs face).points 0))))
  (regionMapsOriginal : ∀ face, regionMaps face = Triangles.Radial.ofAffine (linearMaps face))
  (positions : Fin faceCount → Point Rational → Ambient) {ambient : Ambient}
  (selected : (face : Fin faceCount) × { coordinate : Point Rational //
    Triangles.LiesOnTriangle coordinate ((inputs face).points 0) ((inputs face).points 1)
      ((inputs face).points 2) ∧ positions face coordinate = ambient })

/-- Recover a bounded radial parameter in the same selected original chart and face.

The supplied finite selection retains its actual local triangle membership
and physical image. The original affine matrix and inverse-map equations
derive closed unit-square bounds and the image through the same radial
map, including its collapsed edge; no inverse Jacobian is required.
-/
@[expose] def regionAt :
    (face : Fin faceCount) × { parameter : Point Rational //
      Rational.Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
        positions face ((regionMaps face).eval parameter) = ambient } :=
  let parameter := Triangles.Radial.affineCoordinates (inverseMaps selected.1) selected.2.val
  let covered := covers (inputs selected.1) (matricesOriginal selected.1)
    (linearMapsOriginal selected.1) (inverseMapsOriginal selected.1) (regionMapsOriginal selected.1)
    selected.2.val selected.2.property.1
  ⟨selected.1, parameter, ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1⟩,
    (congrArg (positions selected.1) covered.2.2.2.2).trans selected.2.property.2⟩

/-- Read the unchanged original face selection and its exact retained inverse-map parameter.

The parameter is the original radial-coordinate operation on the selected
local point and supplied inverse map. This readback does not reconstruct
any chart, affine map, matrix or inverse cache.
-/
theorem regionAt_original :
    (regionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      positions selected).1 =
      selected.1 ∧
    (regionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      positions selected).2.val =
      Triangles.Radial.affineCoordinates (inverseMaps selected.1) selected.2.val := ⟨rfl, rfl⟩

end Coverage

include matrixOriginal linearOriginal mapOriginal in
/-- The original radial map reads the three oriented face segments and its collapsed fourth boundary.

The same supplied face, affine matrix and rational map determine every
whole-parameter value. The scale-zero side is the actual first vertex;
no inverse-Jacobian or positive source-frame interpretation is required.
-/
theorem boundary_points (time : Rational) :
    map.eval ⟨time, 0⟩ = Point.Affine.affineCombination (1 - time) (data.points 0) time (data.points 1) ∧
    map.eval ⟨1, time⟩ = Point.Affine.affineCombination (1 - time) (data.points 1) time (data.points 2) ∧
    map.eval ⟨1 - time, 1⟩ = Point.Affine.affineCombination (1 - time) (data.points 2) time (data.points 0) ∧
    map.eval ⟨0, 1 - time⟩ = data.points 0 := by
  have reading (point : Point Rational) : map.eval point =
      linear.eval (Triangles.Radial.map.eval point) := by
    rewrite [mapOriginal]
    exact Triangles.Radial.ofAffine_eval linear point
      (linearOriginal ▸ RationalMap.Affine.defined originalMatrix.matrix (data.points 0) _)
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rewrite [reading, Triangles.Radial.eval, linearOriginal, RationalMap.Affine.eval,
      matrixOriginal, matrix_value]
    apply Point.ext
    all_goals
      dsimp only [Point.Affine.affineCombination, Point.Affine.translationPoint, transform, displacement]
      ring1

include matrixOriginal linearOriginal mapOriginal in
/-- The retained Jacobian pushes the four true boundary velocities to three face displacements and zero.

The original affine, radial and composite derivative banks supply the
whole-parameter Jacobian. The last velocity belongs to the collapsed
scale-zero side, whose mapped derivative is proved zero directly.
-/
theorem boundary_tangents (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (time : Rational) :
    transform (Matrix.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) partials.jacobian)
        (⟨1, 0⟩ : Point Rational) = displacement (data.points 0) (data.points 1) ∧
    transform (Matrix.RationalFunctions.eval (Point.environment (⟨1, time⟩ : Point Rational)) partials.jacobian)
        (⟨0, 1⟩ : Point Rational) = displacement (data.points 1) (data.points 2) ∧
    transform (Matrix.RationalFunctions.eval (Point.environment (⟨1 - time, 1⟩ : Point Rational)) partials.jacobian)
        (⟨-1, 0⟩ : Point Rational) = displacement (data.points 2) (data.points 0) ∧
    transform (Matrix.RationalFunctions.eval (Point.environment (⟨0, 1 - time⟩ : Point Rational)) partials.jacobian)
        (⟨0, -1⟩ : Point Rational) = (⟨0, 0⟩ : Point Rational) := by
  have reading (point : Point Rational) :
      Matrix.RationalFunctions.eval (Point.environment point) partials.jacobian =
        Matrix.mul originalMatrix.matrix ⟨1 - point.y, -point.x, point.y, point.x⟩ := by
    have actual := Triangles.Radial.ofAffine_jacobian originalMatrix.matrix (data.points 0)
      linearOriginal linearPartials radialPartials (partials.cast mapOriginal) point
    rewrite [RationalMap.Expressions.cast_jacobian] at actual
    exact actual
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rewrite [reading, matrixOriginal, matrix_value]
    apply Point.ext
    all_goals dsimp only [transform, Matrix.mul, displacement]; ring1

/-- Cyclic corner columns have the same actual oriented area as the original face input. -/
theorem corner_determinant (input : FaceData) (position : Fin 3) :
    Plane.Point.Determinant.positionDeterminant
      (displacement (input.points position) (input.points (Corner.nextPosition position)))
      (displacement (input.points position) (input.points (Corner.previousPosition position))) = input.area := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with rfl | rfl | rfl
  · rfl
  · change Plane.Point.Determinant.positionDeterminant
      (displacement (input.points 1) (input.points 2)) (displacement (input.points 1) (input.points 0)) = _
    dsimp only [FaceData.area, Plane.Point.Determinant.positionDeterminant, displacement]
    ring1
  · change Plane.Point.Determinant.positionDeterminant
      (displacement (input.points 2) (input.points 0)) (displacement (input.points 2) (input.points 1)) = _
    dsimp only [FaceData.area, Plane.Point.Determinant.positionDeterminant, displacement]
    ring1

/-- Construct the radial affine columns at the same original face's actual cyclic corner.

The original face input and bounded corner position determine both rays.
The stored nonzero area proves invertibility at each position; no new
face owner, orientation choice or scanner is introduced.
-/
def matrixAt (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0) : Matrix.Invertible Rational :=
  let first := displacement (input.points position) (input.points (Corner.nextPosition position))
  let last := displacement (input.points position) (input.points (Corner.previousPosition position))
  let value : Matrix Rational := ⟨first.x, last.x, first.y, last.y⟩
  ⟨value, (corner_determinant input position).trans_ne nonzero⟩

/-- Read the exact cyclic columns without exposing the matrix constructor body. -/
private theorem matrixAt_value_proof (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0) :
    (matrixAt input position nonzero).matrix =
      let first := displacement (input.points position) (input.points (Corner.nextPosition position))
      let last := displacement (input.points position) (input.points (Corner.previousPosition position))
      (⟨first.x, last.x, first.y, last.y⟩ : Matrix Rational) := rfl

/-- The same cyclic matrix retains exactly its two actual original corner columns. -/
theorem matrixAt_value (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0) :
    (matrixAt input position nonzero).matrix =
      let first := displacement (input.points position) (input.points (Corner.nextPosition position))
      let last := displacement (input.points position) (input.points (Corner.previousPosition position))
      (⟨first.x, last.x, first.y, last.y⟩ : Matrix Rational) := matrixAt_value_proof input position nonzero

/-- Every cyclic matrix has the same original signed determinant, without an absolute-value replacement. -/
theorem matrixAt_determinant (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0) :
    (matrixAt input position nonzero).matrix.determinant = input.area := corner_determinant input position

/-- The first cyclic matrix retains the complete original construction without exposing its body. -/
private theorem matrixAt_zero_proof (input : FaceData) (nonzero : input.area ≠ 0) :
    matrixAt input 0 nonzero = matrix input nonzero := rfl

/-- The first cyclic matrix is the complete original radial matrix at all original face inputs. -/
theorem matrixAt_zero (input : FaceData) (nonzero : input.area ≠ 0) :
    matrixAt input 0 nonzero = matrix input nonzero := matrixAt_zero_proof input nonzero

/-- The original face's cached outgoing and incoming rays are the same cyclic matrix columns. -/
theorem matrixAt_columns {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {input : FaceData} (face : Face owner index input) (position : Fin 3) :
    transform (matrixAt input position face.oriented.ne').matrix ⟨1, 0⟩ = face.triangle.edgeVectorAt position ∧
      transform (matrixAt input position face.oriented.ne').matrix ⟨0, 1⟩ = face.triangle.rightVectorAt position := by
  rewrite [face.edgeVector_readback, face.rightVector_readback, matrixAt_value]
  constructor <;> apply Point.ext <;> dsimp only [transform] <;> ring1

/-- The affine map anchored at a genuine cyclic corner reads the same original ordered face vertices. -/
theorem matrixAt_vertices (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0) :
    let actual := RationalMap.Affine.ofMatrix (matrixAt input position nonzero).matrix (input.points position)
    actual.eval ⟨0, 0⟩ = input.points position ∧
      actual.eval ⟨1, 0⟩ = input.points (Corner.nextPosition position) ∧
      actual.eval ⟨0, 1⟩ = input.points (Corner.previousPosition position) := by
  dsimp only
  repeat rewrite [RationalMap.Affine.eval]
  rewrite [matrixAt_value]
  constructor
  · apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, displacement] <;> ring1
  constructor <;> apply Point.ext <;>
    dsimp only [Point.Affine.translationPoint, transform, displacement] <;> ring1

/-- The cyclic affine map is the original affine map evaluated at its true determinant-one reanchoring.

Both original face inputs and the actual cyclic corner remain fixed.
These exact finite coordinate identities derive the reparametrization;
they do not identify independent map or metric owners as records.
-/
theorem matrixAt_affine (input : FaceData) (position : Fin 3) (nonzero : input.area ≠ 0)
    (point : Point Rational) :
    (RationalMap.Affine.ofMatrix (matrixAt input position nonzero).matrix (input.points position)).eval point =
      (RationalMap.Affine.ofMatrix (matrix input nonzero).matrix (input.points 0)).eval
        (if position.val = 0 then point
        else if position.val = 1 then ⟨1 - point.x - point.y, point.x⟩
        else ⟨point.y, 1 - point.x - point.y⟩) := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with rfl | rfl | rfl
  · rewrite [matrixAt_zero]
    rfl
  · change (RationalMap.Affine.ofMatrix (matrixAt input 1 nonzero).matrix (input.points 1)).eval point =
      (RationalMap.Affine.ofMatrix (matrix input nonzero).matrix (input.points 0)).eval
        ⟨1 - point.x - point.y, point.x⟩
    rewrite [RationalMap.Affine.eval, RationalMap.Affine.eval, matrixAt_value, matrix_value]
    rewrite [show Corner.nextPosition (1 : Fin 3) = 2 by decide,
      show Corner.previousPosition (1 : Fin 3) = 0 by decide]
    apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, displacement] <;> ring1
  · change (RationalMap.Affine.ofMatrix (matrixAt input 2 nonzero).matrix (input.points 2)).eval point =
      (RationalMap.Affine.ofMatrix (matrix input nonzero).matrix (input.points 0)).eval
        ⟨point.y, 1 - point.x - point.y⟩
    rewrite [RationalMap.Affine.eval, RationalMap.Affine.eval, matrixAt_value, matrix_value]
    rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide,
      show Corner.previousPosition (2 : Fin 3) = 1 by decide]
    apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, displacement] <;> ring1

section BoundarySewing

open Purelib.Topology.Surface.Triangulation (Gluing Incidence)

variable (parameterPoint parameterTangent : Fin 4 → Rational → Point Rational)
variable (pointOriginal : ∀ side time, parameterPoint side time =
  if side.val = 0 then ⟨time, 0⟩ else if side.val = 1 then ⟨1, time⟩
  else if side.val = 2 then ⟨1 - time, 1⟩ else ⟨0, 1 - time⟩)
variable (tangentOriginal : ∀ side time, parameterTangent side time =
  if side.val = 0 then ⟨1, 0⟩ else if side.val = 1 then ⟨0, 1⟩
  else if side.val = 2 then ⟨-1, 0⟩ else ⟨0, -1⟩)

include matrixOriginal linearOriginal mapOriginal pointOriginal

/-- Each retained active parameter side reads the same original face segment for every parameter. -/
private theorem active_point (side : Fin 3) (time : Rational) :
    map.eval (parameterPoint side.castSucc time) =
      Point.Affine.affineCombination (1 - time) (data.points side) time
        (data.points (Corner.nextPosition side)) := by
  have actual := boundary_points data matrixOriginal linearOriginal mapOriginal time
  have cases : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rewrite [pointOriginal]
  rcases cases with rfl | rfl | rfl
  · exact actual.1
  · exact actual.2.1
  · exact actual.2.2.1

include tangentOriginal in
/-- The same actual radial Jacobian takes each retained active velocity to its original face displacement. -/
private theorem active_tangent (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (side : Fin 3) (time : Rational) :
    transform (Matrix.RationalFunctions.eval (parameterPoint side.castSucc time).environment partials.jacobian)
      (parameterTangent side.castSucc time) =
        displacement (data.points side) (data.points (Corner.nextPosition side)) := by
  have actual := boundary_tangents data matrixOriginal linearOriginal mapOriginal
    linearPartials radialPartials partials time
  have cases : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rewrite [pointOriginal, tangentOriginal]
  rcases cases with rfl | rfl | rfl
  · exact actual.1
  · exact actual.2.1
  · exact actual.2.2.1

variable {chart : RationalMap} (chartMatrix : Matrix Rational) (offset : Point Rational)
  (chartOriginal : chart = RationalMap.Affine.ofMatrix chartMatrix offset)

include chartOriginal

/-- The supplied affine chart takes the actual radial side to the segment between its true physical vertices. -/
private theorem active_image (side : Fin 3) (time : Rational) :
    chart.eval (map.eval (parameterPoint side.castSucc time)) =
      Point.Affine.affineCombination (1 - time) (chart.eval (data.points side)) time
        (chart.eval (data.points (Corner.nextPosition side))) := by
  rewrite [active_point data matrixOriginal linearOriginal mapOriginal parameterPoint pointOriginal,
    chartOriginal, RationalMap.Affine.eval, RationalMap.Affine.eval, RationalMap.Affine.eval]
  apply Point.ext
  all_goals dsimp only [Point.Affine.affineCombination, Point.Affine.translationPoint, transform]; ring1

include tangentOriginal in
/-- The two supplied Jacobian banks push the same active radial velocity to its true physical displacement. -/
private theorem active_velocity (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (chartPartials : RationalMap.Expressions chart) (chartAdmitted : ∀ point, chartPartials.Admitted point)
    (chartData : ∀ point, RationalMap.Differential chartPartials point (chartAdmitted point))
    (side : Fin 3) (time : Rational) :
    transform (chartData (map.eval (parameterPoint side.castSucc time))).jacobian
      (transform (Matrix.RationalFunctions.eval (parameterPoint side.castSucc time).environment partials.jacobian)
        (parameterTangent side.castSucc time)) =
      displacement (chart.eval (data.points side)) (chart.eval (data.points (Corner.nextPosition side))) := by
  rewrite [active_tangent data matrixOriginal linearOriginal mapOriginal parameterPoint parameterTangent
    pointOriginal tangentOriginal linearPartials radialPartials partials]
  rewrite [(chartData _).jacobian_eq, RationalMap.Affine.jacobian chartMatrix offset chartOriginal,
    chartOriginal, RationalMap.Affine.eval, RationalMap.Affine.eval]
  rewrite [← Point.Vector.transform_displacement]
  apply Point.ext
  all_goals dsimp only [displacement, Point.Affine.translationPoint]; ring1

omit chartOriginal in
include tangentOriginal in
/-- The collapsed radial occurrence has its actual constant physical image and zero pushed velocity.

The original supplied square-side readings, radial and chart Jacobian
caches remain unchanged. The inner mapped tangent is zero before applying
the outer chart; this makes no claim about a coordinate-frame correction
along the collapsed parameter side.
-/
theorem collapsed_boundary (linearPartials : RationalMap.Expressions linear)
    (radialPartials : RationalMap.Expressions Triangles.Radial.map) (partials : RationalMap.Expressions map)
    (chart : RationalMap) (chartPartials : RationalMap.Expressions chart)
    (chartAdmitted : ∀ point, chartPartials.Admitted point)
    (chartData : ∀ point, RationalMap.Differential chartPartials point (chartAdmitted point))
    (time : Rational) :
    chart.eval (map.eval (parameterPoint 3 time)) = chart.eval (data.points 0) ∧
      transform (chartData (map.eval (parameterPoint 3 time))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint 3 time).environment partials.jacobian)
          (parameterTangent 3 time)) = (⟨0, 0⟩ : Point Rational) := by
  constructor
  · apply congrArg chart.eval
    rewrite [pointOriginal]
    exact (boundary_points data matrixOriginal linearOriginal mapOriginal time).2.2.2
  · have actual := (boundary_tangents data matrixOriginal linearOriginal mapOriginal
      linearPartials radialPartials partials time).2.2.2
    rewrite [pointOriginal, tangentOriginal]
    change transform (chartData (map.eval (⟨0, 1 - time⟩ : Point Rational))).jacobian
      (transform (Matrix.RationalFunctions.eval (⟨0, 1 - time⟩ : Point Rational).environment partials.jacobian)
        (⟨0, -1⟩ : Point Rational)) = (⟨0, 0⟩ : Point Rational)
    rewrite [actual]
    exact Point.Vector.transform_zero _

end BoundarySewing

section PairedBoundaries

open Purelib.Topology.Surface.Triangulation (Gluing Incidence)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Checked original incidence derives opposite physical radial sides in their supplied affine charts.

Every face retains its actual radial map, derivative banks and chart data.
True chart-vertex readbacks tie both occurrences to the same original global
vertices. The inverse incidence table derives their directed endpoint
reversal; whole-time position and pushed-velocity reversal follow from the
actual affine maps, rather than being supplied as seam hypotheses.
-/
theorem paired_boundaries (checked : Incidence gluing)
    (inputs : Fin faceCount → FaceData) (physical : Fin vertexCount → Point Rational)
    (nonzero : ∀ face, (inputs face).area ≠ 0)
    (matrices : Fin faceCount → Matrix.Invertible Rational)
    (matrixOriginal : ∀ face, matrices face = matrix (inputs face) (nonzero face))
    (linears maps charts : Fin faceCount → RationalMap)
    (linearOriginal : ∀ face,
      linears face = RationalMap.Affine.ofMatrix (matrices face).matrix ((inputs face).points 0))
    (mapOriginal : ∀ face, maps face = Triangles.Radial.ofAffine (linears face))
    (linearPartials : ∀ face, RationalMap.Expressions (linears face))
    (radialPartials : RationalMap.Expressions Triangles.Radial.map)
    (partials : ∀ face, RationalMap.Expressions (maps face))
    (chartMatrices : Fin faceCount → Matrix Rational) (offsets : Fin faceCount → Point Rational)
    (chartOriginal : ∀ face, charts face = RationalMap.Affine.ofMatrix (chartMatrices face) (offsets face))
    (chartPartials : ∀ face, RationalMap.Expressions (charts face))
    (chartAdmitted : ∀ face point, (chartPartials face).Admitted point)
    (chartData : ∀ face point, RationalMap.Differential (chartPartials face) point (chartAdmitted face point))
    (vertices : ∀ corner : Corner owner,
      (charts corner.face).eval ((inputs corner.face).points corner.position) = physical corner.vertex)
    (parameterPoint parameterTangent : Fin 4 → Rational → Point Rational)
    (pointOriginal : ∀ side time, parameterPoint side time =
      if side.val = 0 then ⟨time, 0⟩ else if side.val = 1 then ⟨1, time⟩
      else if side.val = 2 then ⟨1 - time, 1⟩ else ⟨0, 1 - time⟩)
    (tangentOriginal : ∀ side time, parameterTangent side time =
      if side.val = 0 then ⟨1, 0⟩ else if side.val = 1 then ⟨0, 1⟩
      else if side.val = 2 then ⟨-1, 0⟩ else ⟨0, -1⟩)
    (pair : (Fin faceCount × Fin 4) × (Fin faceCount × Fin 4)) (member : pair ∈ checked.radialPairs)
    (time : Rational) :
    (charts pair.2.1).eval ((maps pair.2.1).eval (parameterPoint pair.2.2 time)) =
        (charts pair.1.1).eval ((maps pair.1.1).eval (parameterPoint pair.1.2 (1 - time))) ∧
      transform (chartData pair.2.1 ((maps pair.2.1).eval (parameterPoint pair.2.2 time))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint pair.2.2 time).environment
          (partials pair.2.1).jacobian) (parameterTangent pair.2.2 time)) =
      opposite (transform (chartData pair.1.1 ((maps pair.1.1).eval
          (parameterPoint pair.1.2 (1 - time)))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint pair.1.2 (1 - time)).environment
          (partials pair.1.1).jacobian) (parameterTangent pair.1.2 (1 - time)))) := by
  have position (corner : Corner owner) (sample : Rational) :
      (charts corner.face).eval ((maps corner.face).eval (parameterPoint corner.position.castSucc sample)) =
        Point.Affine.affineCombination (1 - sample) (physical corner.vertex) sample (physical corner.next.vertex) := by
    have actual := active_image (inputs corner.face) (matrixOriginal corner.face) (linearOriginal corner.face)
      (mapOriginal corner.face) parameterPoint pointOriginal
      (chartMatrices corner.face) (offsets corner.face) (chartOriginal corner.face) corner.position sample
    have nextVertex := vertices corner.next
    change (charts corner.face).eval ((inputs corner.face).points (Corner.nextPosition corner.position)) =
      physical corner.next.vertex at nextVertex
    rewrite [vertices corner, nextVertex] at actual
    exact actual
  have velocity (corner : Corner owner) (sample : Rational) :
      transform (chartData corner.face
        ((maps corner.face).eval (parameterPoint corner.position.castSucc sample))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint corner.position.castSucc sample).environment
          (partials corner.face).jacobian) (parameterTangent corner.position.castSucc sample)) =
        displacement (physical corner.vertex) (physical corner.next.vertex) := by
    have actual := active_velocity (inputs corner.face) (matrixOriginal corner.face) (linearOriginal corner.face)
      (mapOriginal corner.face) parameterPoint parameterTangent pointOriginal tangentOriginal
      (chartMatrices corner.face) (offsets corner.face) (chartOriginal corner.face)
      (linearPartials corner.face) radialPartials (partials corner.face) (chartPartials corner.face)
      (chartAdmitted corner.face) (chartData corner.face) corner.position sample
    have nextVertex := vertices corner.next
    change (charts corner.face).eval ((inputs corner.face).points (Corner.nextPosition corner.position)) =
      physical corner.next.vertex at nextVertex
    rewrite [vertices corner, nextVertex] at actual
    exact actual
  obtain ⟨first, last, firstSide, lastSide, edge⟩ := checked.radialPairs_corners pair member
  have begin : last.vertex = first.next.vertex := congrArg Stokes.OrientedEdge.start edge
  have finish : last.next.vertex = first.vertex := congrArg Stokes.OrientedEdge.finish edge
  constructor
  · rewrite [firstSide, lastSide]
    change (charts last.face).eval ((maps last.face).eval (parameterPoint last.position.castSucc time)) =
      (charts first.face).eval ((maps first.face).eval (parameterPoint first.position.castSucc (1 - time)))
    rewrite [position last, position first, begin, finish]
    apply Point.ext
    all_goals dsimp only [Point.Affine.affineCombination]; ring1
  · rewrite [firstSide, lastSide]
    change transform (chartData last.face ((maps last.face).eval
        (parameterPoint last.position.castSucc time))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint last.position.castSucc time).environment
          (partials last.face).jacobian) (parameterTangent last.position.castSucc time)) =
      opposite (transform (chartData first.face ((maps first.face).eval
          (parameterPoint first.position.castSucc (1 - time)))).jacobian
        (transform (Matrix.RationalFunctions.eval (parameterPoint first.position.castSucc (1 - time)).environment
          (partials first.face).jacobian) (parameterTangent first.position.castSucc (1 - time))))
    rewrite [velocity last, velocity first, begin, finish]
    exact Point.Vector.displacement_reverse _ _

end PairedBoundaries

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

section

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap SegmentPoint)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- An existing local radial parameter retains its bounds and exact original-map image. -/
abbrev Preimage (map : RationalMap) (point : Point Rational) : Type :=
  { parameter : Point Rational // Rational.Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
      map.eval parameter = point }

/-- An existing affine-coordinate preimage retains its unit-triangle membership and original image. -/
abbrev AffinePreimage (linear : RationalMap) (point : Point Rational) : Type :=
  { parameter : Point Rational // Triangles.LiesOnTriangle parameter ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ∧
      linear.eval parameter = point }

/-- Rotate the computed original radial weights into the same face's requested cyclic source order. -/
def weightsAt (parameter : Point Rational) (position : Fin 3) : Rational × Rational × Rational :=
  let original := Triangles.Radial.weights parameter
  if position.val = 0 then original
  else if position.val = 1 then ⟨original.2.1, original.2.2, original.1⟩
  else ⟨original.2.2, original.1, original.2.1⟩

/-- The complete cyclic tuple retains the same three computed original weights without reevaluating a map. -/
theorem weightsAt_factory (parameter : Point Rational) (position : Fin 3) :
    weightsAt parameter position =
      let original := Triangles.Radial.weights parameter
      if position.val = 0 then original
      else if position.val = 1 then ⟨original.2.1, original.2.2, original.1⟩
      else ⟨original.2.2, original.1, original.2.1⟩ := by rfl

/-- Every cyclic order preserves the genuine nonnegative unit-square coefficients. -/
theorem weightsAt_nonnegative (parameter : Point Rational) (position : Fin 3)
    (inside : Rational.Box.unit.Contains ⟨parameter.x, parameter.y⟩) :
    0 ≤ (weightsAt parameter position).1 ∧ 0 ≤ (weightsAt parameter position).2.1 ∧
      0 ≤ (weightsAt parameter position).2.2 := by
  have actual := Triangles.Radial.weights_nonnegative parameter inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  · exact actual
  · exact ⟨actual.2.1, actual.2.2, actual.1⟩
  · exact ⟨actual.2.2, actual.1, actual.2.1⟩

/-- Every cyclic tuple has the same original unit total, including collapsed parameters. -/
theorem weightsAt_normalized (parameter : Point Rational) (position : Fin 3) :
    (weightsAt parameter position).1 + (weightsAt parameter position).2.1 +
      (weightsAt parameter position).2.2 = 1 := by
  have actual := Triangles.Radial.weights_normalized parameter
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  · exact actual
  · change (Triangles.Radial.weights parameter).2.1 + (Triangles.Radial.weights parameter).2.2 +
      (Triangles.Radial.weights parameter).1 = 1
    exact (show (Triangles.Radial.weights parameter).2.1 + (Triangles.Radial.weights parameter).2.2 +
      (Triangles.Radial.weights parameter).1 = (Triangles.Radial.weights parameter).1 +
        (Triangles.Radial.weights parameter).2.1 + (Triangles.Radial.weights parameter).2.2 by ring1).trans actual
  · change (Triangles.Radial.weights parameter).2.2 + (Triangles.Radial.weights parameter).1 +
      (Triangles.Radial.weights parameter).2.1 = 1
    exact (show (Triangles.Radial.weights parameter).2.2 + (Triangles.Radial.weights parameter).1 +
      (Triangles.Radial.weights parameter).2.1 = (Triangles.Radial.weights parameter).1 +
        (Triangles.Radial.weights parameter).2.1 + (Triangles.Radial.weights parameter).2.2 by ring1).trans actual

/-- Strict unit-square parameters give strictly positive original radial weights. -/
theorem weightsAt_positive (parameter : Point Rational)
    (scalePositive : 0 < parameter.x) (scaleUpper : parameter.x < 1)
    (timePositive : 0 < parameter.y) (timeUpper : parameter.y < 1) :
    0 < (weightsAt parameter 0).1 ∧ 0 < (weightsAt parameter 0).2.1 ∧
      0 < (weightsAt parameter 0).2.2 := by
  rewrite [weightsAt_factory, Triangles.Radial.weights_factory]
  change 0 < 1 - parameter.x ∧ 0 < parameter.x * (1 - parameter.y) ∧
    0 < parameter.x * parameter.y
  exact ⟨Fraction.Order.Arithmetic.sub_pos_direct scaleUpper,
    Fraction.Order.Arithmetic.mul_pos_direct scalePositive (Fraction.Order.Arithmetic.sub_pos_direct timeUpper),
    Fraction.Order.Arithmetic.mul_pos_direct scalePositive timePositive⟩

variable (data : FaceData) {nonzero : data.area ≠ 0} {originalMatrix : Matrix.Invertible Rational}
  (matrixOriginal : originalMatrix = matrix data nonzero)
  {linear map : RationalMap}
  (linearOriginal : linear = RationalMap.Affine.ofMatrix originalMatrix.matrix (data.points 0))
  (mapOriginal : map = Triangles.Radial.ofAffine linear)

include linearOriginal mapOriginal in
/-- Materialize only a missing radial parameter from the same retained affine preimage.

The original coordinate operation handles the collapsed vertex convention.
Bounds and image follow from its existing coverage theorem and the same
retained affine map; no inverse map or parent coverage is evaluated.
-/
def preimageOfAffine (point : Point Rational) (saved : AffinePreimage linear point) : Preimage map point :=
  let parameter := Triangles.Radial.coordinates saved.val
  let covered := Triangles.Radial.covers saved.val saved.property.1
  let forward := (congrArg (fun original : RationalMap => original.eval parameter) mapOriginal).trans
    (Triangles.Radial.ofAffine_eval linear parameter
      (linearOriginal ▸ RationalMap.Affine.defined originalMatrix.matrix (data.points 0) _))
  ⟨parameter, ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1⟩,
    forward.trans ((congrArg linear.eval covered.2.2.2.2).trans saved.property.2)⟩

include linearOriginal mapOriginal in
/-- The complete affine-preimage handoff retains the original coordinate operation and any valid proof fields. -/
theorem preimageOfAffine_factory (point : Point Rational) (saved : AffinePreimage linear point)
    (inside : Rational.Box.unit.Contains
      ⟨(Triangles.Radial.coordinates saved.val).x, (Triangles.Radial.coordinates saved.val).y⟩)
    (imageOriginal : map.eval (Triangles.Radial.coordinates saved.val) = point) :
    preimageOfAffine data linearOriginal mapOriginal point saved =
      ⟨Triangles.Radial.coordinates saved.val, inside, imageOriginal⟩ := by rfl

include linearOriginal mapOriginal in
/-- Affine-cache adoption evaluates only the original radial coordinate operation on its saved point. -/
theorem preimageOfAffine_parameter (point : Point Rational) (saved : AffinePreimage linear point) :
    (preimageOfAffine data linearOriginal mapOriginal point saved).val = Triangles.Radial.coordinates saved.val :=
      by rfl

include matrixOriginal linearOriginal mapOriginal in
/-- Original cyclic weights evaluate to the same retained face-map point at every parameter.

The actual original affine columns and radial map determine the identity.
The point equation holds also on the collapsed edge and uses no inverse
Jacobian, geometric selection or existential coordinate extraction.
-/
theorem weightsAt_image (parameter : Point Rational) (position : Fin 3) :
    Point.Affine.affineCombinationThree (weightsAt parameter position).1 (data.points position)
      (weightsAt parameter position).2.1 (data.points (Corner.nextPosition position))
      (weightsAt parameter position).2.2 (data.points (Corner.previousPosition position)) = map.eval parameter := by
  rewrite [weightsAt_factory, Triangles.Radial.weights_factory]
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  all_goals
    first
    | change Point.Affine.affineCombinationThree (1 - parameter.x) (data.points 0)
        (parameter.x * (1 - parameter.y)) (data.points 1) (parameter.x * parameter.y) (data.points 2) = _
    | change Point.Affine.affineCombinationThree (parameter.x * (1 - parameter.y)) (data.points 1)
        (parameter.x * parameter.y) (data.points 2) (1 - parameter.x) (data.points 0) = _
    | change Point.Affine.affineCombinationThree (parameter.x * parameter.y) (data.points 2)
        (1 - parameter.x) (data.points 0) (parameter.x * (1 - parameter.y)) (data.points 1) = _
  all_goals
    rewrite [mapOriginal, Triangles.Radial.ofAffine_eval linear parameter
      (linearOriginal ▸ RationalMap.Affine.defined originalMatrix.matrix (data.points 0) _),
      Triangles.Radial.eval, linearOriginal, RationalMap.Affine.eval, matrixOriginal, matrix_value]
    apply Point.ext
    all_goals
      dsimp only [Point.Affine.affineCombinationThree, Point.Affine.translationPoint,
        Point.Vector.transform, Point.Vector.displacement]
      ring1

include matrixOriginal linearOriginal mapOriginal in
/-- Construct the original face interior point at a strict radial parameter.

The three retained weights are the original `weightsAt` tuple, and the
point is the same supplied radial map evaluation. Strict bounds exclude all
four sides of the parameter square without requiring an inverse map.
-/
def interiorAt (parameter : Point Rational)
    (scalePositive : 0 < parameter.x) (scaleUpper : parameter.x < 1)
    (timePositive : 0 < parameter.y) (timeUpper : parameter.y < 1) :
    InteriorPoint (data.points 0) (data.points 1) (data.points 2) :=
  let weights := weightsAt parameter 0
  let positive := weightsAt_positive parameter scalePositive scaleUpper timePositive timeUpper
  ⟨⟨weights.1, positive.1⟩, ⟨weights.2.1, positive.2.1⟩, ⟨weights.2.2, positive.2.2⟩,
    weightsAt_normalized parameter 0, map.eval parameter,
    (weightsAt_image data matrixOriginal linearOriginal mapOriginal parameter 0).symm⟩

include matrixOriginal linearOriginal mapOriginal in
/-- The interior construction retains the original weights and map evaluation. -/
theorem interiorAt_readback (parameter : Point Rational)
    (scalePositive : 0 < parameter.x) (scaleUpper : parameter.x < 1)
    (timePositive : 0 < parameter.y) (timeUpper : parameter.y < 1) :
    let interior := interiorAt data matrixOriginal linearOriginal mapOriginal parameter
      scalePositive scaleUpper timePositive timeUpper
    interior.firstWeight = 1 - parameter.x ∧
      interior.secondWeight = parameter.x * (1 - parameter.y) ∧
      interior.thirdWeight = parameter.x * parameter.y ∧ interior.point = map.eval parameter := by
  change (weightsAt parameter 0).1 = 1 - parameter.x ∧
    (weightsAt parameter 0).2.1 = parameter.x * (1 - parameter.y) ∧
    (weightsAt parameter 0).2.2 = parameter.x * parameter.y ∧ map.eval parameter = map.eval parameter
  rewrite [weightsAt_factory, Triangles.Radial.weights_factory]
  exact ⟨rfl, rfl, rfl, rfl⟩

include matrixOriginal linearOriginal mapOriginal in
/-- Select an insertion child from the same retained parent radial preimage.

The three original coefficients are computed once. The original insertion's
selector and containment constructor consume their genuine bounds, total
and original point equation; no parent map or inverse is evaluated here.
-/
def locateInsertion (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (point : Point Rational) (saved : Preimage map point) :
    { position : Fin 3 // interior.ChildContains point position } :=
  let weights := weightsAt saved.val 0
  let lower := weightsAt_nonnegative saved.val 0 saved.property.1
  interior.locate point weights.1 weights.2.1 weights.2.2 lower.1 lower.2.1 lower.2.2
    (weightsAt_normalized saved.val 0)
    ((weightsAt_image data matrixOriginal linearOriginal mapOriginal saved.val 0).trans saved.property.2)

include matrixOriginal linearOriginal mapOriginal in
/-- The complete insertion selection consumes the exact saved preimage and original locate operation. -/
theorem locateInsertion_factory
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (point : Point Rational) (saved : Preimage map point) :
    locateInsertion data matrixOriginal linearOriginal mapOriginal interior point saved =
      let weights := weightsAt saved.val 0
      let lower := weightsAt_nonnegative saved.val 0 saved.property.1
      interior.locate point weights.1 weights.2.1 weights.2.2 lower.1 lower.2.1 lower.2.2
        (weightsAt_normalized saved.val 0)
        ((weightsAt_image data matrixOriginal linearOriginal mapOriginal saved.val 0).trans saved.property.2) := by
  rfl

include matrixOriginal linearOriginal mapOriginal in
/-- The adopted insertion index is the original numerical selector on the retained preimage weights. -/
theorem locateInsertion_index
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (point : Point Rational) (saved : Preimage map point) :
    (locateInsertion data matrixOriginal linearOriginal mapOriginal interior point saved).val =
      interior.childIndex (weightsAt saved.val 0).1 (weightsAt saved.val 0).2.1 (weightsAt saved.val 0).2.2 :=
  interior.locate_index point _ _ _ _ _ _ _ _

include matrixOriginal linearOriginal mapOriginal in
/-- Select an edge child from its same retained parent preimage and actual cyclic edge position. -/
def locateEdge (position : Fin 3)
    (edge : SegmentPoint (data.points position) (data.points (Corner.nextPosition position)))
    (point : Point Rational) (saved : Preimage map point) :
    { half : Fin 2 // edge.ChildContains (data.points (Corner.previousPosition position)) point half } :=
  let weights := weightsAt saved.val position
  let lower := weightsAt_nonnegative saved.val position saved.property.1
  edge.locate (data.points (Corner.previousPosition position)) point weights.1 weights.2.1 weights.2.2
    lower.1 lower.2.1 lower.2.2 (weightsAt_normalized saved.val position)
    ((weightsAt_image data matrixOriginal linearOriginal mapOriginal saved.val position).trans saved.property.2)

include matrixOriginal linearOriginal mapOriginal in
/-- The complete edge selection adopts the original cyclic occurrence and exact saved preimage coefficients. -/
theorem locateEdge_factory (position : Fin 3)
    (edge : SegmentPoint (data.points position) (data.points (Corner.nextPosition position)))
    (point : Point Rational) (saved : Preimage map point) :
    locateEdge data matrixOriginal linearOriginal mapOriginal position edge point saved =
      let weights := weightsAt saved.val position
      let lower := weightsAt_nonnegative saved.val position saved.property.1
      edge.locate (data.points (Corner.previousPosition position)) point weights.1 weights.2.1 weights.2.2
        lower.1 lower.2.1 lower.2.2 (weightsAt_normalized saved.val position)
        ((weightsAt_image data matrixOriginal linearOriginal mapOriginal saved.val position).trans saved.property.2)
          := by
  rfl

include matrixOriginal linearOriginal mapOriginal in
/-- The selected original half is exactly the existing two-ratio branch on the saved cyclic coefficients. -/
theorem locateEdge_index (position : Fin 3)
    (edge : SegmentPoint (data.points position) (data.points (Corner.nextPosition position)))
    (point : Point Rational) (saved : Preimage map point) :
    (locateEdge data matrixOriginal linearOriginal mapOriginal position edge point saved).val =
      edge.childIndex (weightsAt saved.val position).1 (weightsAt saved.val position).2.1 :=
  edge.locate_index _ point _ _ _ _ _ _ _ _

end

section

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Rat.Fraction (Rational)

universe u

variable {Ambient : Type u} {faceCount : Nat}
  (inputs : Fin faceCount → FaceData) {nonzero : ∀ face, (inputs face).area ≠ 0}
  {matrices : Fin faceCount → Matrix.Invertible Rational}
  (matricesOriginal : ∀ face, matrices face = matrix (inputs face) (nonzero face))
  {linearMaps inverseMaps regionMaps : Fin faceCount → RationalMap}
  (linearMapsOriginal : ∀ face,
    linearMaps face = RationalMap.Affine.ofMatrix (matrices face).matrix ((inputs face).points 0))
  (inverseMapsOriginal : ∀ face, inverseMaps face = RationalMap.Affine.ofMatrix
    (matrices face).inverse.matrix (transform (matrices face).inverse.matrix (opposite ((inputs face).points 0))))
  (regionMapsOriginal : ∀ face, regionMaps face = Triangles.Radial.ofAffine (linearMaps face))
  (positions : Fin faceCount → Point Rational → Ambient) {ambient : Ambient}
  (selected : (face : Fin faceCount) × { coordinate : Point Rational //
    LiesOnTriangle coordinate ((inputs face).points 0) ((inputs face).points 1)
      ((inputs face).points 2) ∧ positions face coordinate = ambient })

/-- The original radial handoff retains the same selected local point, before applying its physical chart. -/
theorem regionAt_local :
    (regionMaps selected.1).eval
      (regionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
        positions selected).2.val = selected.2.val :=
  (covers (inputs selected.1) (matricesOriginal selected.1) (linearMapsOriginal selected.1)
    (inverseMapsOriginal selected.1) (regionMapsOriginal selected.1) selected.2.val selected.2.property.1).2.2.2.2

variable
  (cached : (face : Fin faceCount) × { parameter : Point Rational //
    Rational.Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
      positions face ((regionMaps face).eval parameter) = ambient })
  (cachedOriginal : cached = regionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal
    regionMapsOriginal positions selected)

/-- Adopt a complete saved original region handoff as the same bounded local preimage.

The existing parameter is returned by its getter. Its local image follows
from the exact whole-cache equation and original inverse-map theorem;
no region handoff, chart coverage or inverse evaluation is executed again.
-/
def preimageOfRegionAt : Preimage (regionMaps selected.1) selected.2.val :=
  let parameterOriginal := congrArg (fun result => result.2.val) cachedOriginal
  ⟨cached.2.val, cached.2.property.1,
    (congrArg (regionMaps selected.1).eval parameterOriginal).trans
      (regionAt_local inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
        positions selected)⟩

/-- The complete preimage view retains the actual saved parameter, its bounds and original local-image proof. -/
theorem preimageOfRegionAt_factory :
    preimageOfRegionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      positions selected cached cachedOriginal =
      let parameterOriginal := congrArg (fun result => result.2.val) cachedOriginal
      ⟨cached.2.val, cached.2.property.1,
        (congrArg (regionMaps selected.1).eval parameterOriginal).trans
          (regionAt_local inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
            positions selected)⟩ := by rfl

/-- Saved-region adoption returns the original parameter pointer without another coordinate operation. -/
theorem preimageOfRegionAt_parameter :
    (preimageOfRegionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      positions selected cached cachedOriginal).val = cached.2.val := by rfl

end

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)

universe u

/-- A completed original radial coverage result retains its face, parameter, bounds and physical image. -/
abbrev RegionQuery {Ambient : Type u} {faceCount : Nat}
    (maps : Fin faceCount → RationalMap) (positions : Fin faceCount → Point Rational → Ambient)
    (ambient : Ambient) : Type :=
  (face : Fin faceCount) × { parameter : Point Rational // Box.unit.Contains ⟨parameter.x, parameter.y⟩ ∧
    positions face ((maps face).eval parameter) = ambient }

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

section InteriorNeighborhood

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform displacement)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable (data : FaceData)

/-- Compute a native coordinate clearance from the retained positive weights and supplied inverse coefficients.

The original inverse coefficient matrix is a supplied cache. Its finite
sum of squares bounds affine coordinate variation; the original three
positive weights leave room on every side of the same parent triangle.
-/
def interiorRadius (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) : Rational :=
  let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
  let size := inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2
  min 1 (margin ^ 2 / 64 / (size + 1))

private theorem sum_nonnegative {first second : Rational} (firstLower : 0 ≤ first) (secondLower : 0 ≤ second) :
    0 ≤ first + second :=
  (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct firstLower secondLower)

private theorem sixtyFour_positive : (0 : Rational) < 64 :=
  Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)

private theorem margin_positive (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) :
    0 < min interior.firstWeight (min interior.secondWeight interior.thirdWeight) :=
  Basic.lt_min interior.firstPositive (Basic.lt_min interior.secondPositive interior.thirdPositive)

private theorem size_nonnegative (inverseMatrix : Matrix Rational) :
    0 ≤ inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2 :=
  sum_nonnegative (sum_nonnegative
    (sum_nonnegative (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
    (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _)

/-- The computed original native clearance is strictly positive. -/
theorem interiorRadius_positive (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) : 0 < interiorRadius data interior inverseMatrix := by
  have margin := margin_positive data interior
  have size := size_nonnegative inverseMatrix
  have denominator : 0 < inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 +
      inverseMatrix.d ^ 2 + 1 := by
    exact size.trans_lt ((show inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 +
      inverseMatrix.d ^ 2 = (inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 +
        inverseMatrix.d ^ 2) + 0 by ring1).trans_lt
          (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) _))
  change 0 < min 1 ((_ / 64) / _)
  have squarePositive := (Arithmetic.mul_pos_direct margin margin).trans_eq (show
    min interior.firstWeight (min interior.secondWeight interior.thirdWeight) *
      min interior.firstWeight (min interior.secondWeight interior.thirdWeight) =
        (min interior.firstWeight (min interior.secondWeight interior.thirdWeight)) ^ 2 by ring1)
  exact Basic.lt_min (by decide)
    (Field.div_pos_direct (Field.div_pos_direct squarePositive sixtyFour_positive) denominator)

/-- The full native-radius factory retains the original weights and same supplied inverse coefficients. -/
theorem interiorRadius_factory
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) :
    interiorRadius data interior inverseMatrix =
      let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
      let size := inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2
      min 1 (margin ^ 2 / 64 / (size + 1)) := by rfl

private theorem square_budget (margin : Rational) : 2 * (margin ^ 2 / 64) ≤ (margin / 4) ^ 2 := by
  have initial := Fraction.Field.div_mul_cancel_of_ne (margin ^ 2) 64 sixtyFour_positive.ne'
  have quarter := Fraction.Field.div_mul_cancel_of_ne margin 4 (by decide : (4 : Rational) ≠ 0)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (64 : Rational)) _ sixtyFour_positive
  calc
    (2 * (margin ^ 2 / 64)) * 64 = 2 * ((margin ^ 2 / 64) * 64) := by ring1
    _ = 2 * margin ^ 2 := congrArg (fun value : Rational => 2 * value) initial
    _ ≤ 4 * margin ^ 2 := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide : (2 : Rational) ≤ 4) (Arithmetic.sq_nonneg_direct margin)
    _ = 4 * ((margin / 4) * 4) ^ 2 :=
      (congrArg (fun value : Rational => 4 * value ^ 2) quarter).symm
    _ = (margin / 4) ^ 2 * 64 := by ring1

private theorem radius_budget (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) :
    let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
    let size := inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2
    size * (2 * interiorRadius data interior inverseMatrix ^ 2) ≤ (margin / 4) ^ 2 := by
  dsimp only
  let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
  let size := inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2
  let radius := interiorRadius data interior inverseMatrix
  have positive := interiorRadius_positive data interior inverseMatrix
  have nonnegative := size_nonnegative inverseMatrix
  have one : radius ≤ 1 := Basic.min_le_left _ _
  have bound : radius ≤ margin ^ 2 / 64 / (size + 1) := Basic.min_le_right _ _
  have denominator : 0 < size + 1 :=
    nonnegative.trans_lt ((show size = size + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) size))
  have square : radius ^ 2 ≤ radius :=
    (show radius ^ 2 = radius * radius by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct one positive.le).trans_eq (by ring1))
  have sizeBound : size ≤ size + 1 :=
    (show size = size + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl size) (by decide : (0 : Rational) ≤ 1))
  have sizePositive : 0 ≤ size + 1 :=
    sum_nonnegative nonnegative (by decide)
  calc
    size * (2 * radius ^ 2) ≤ size * (2 * radius) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct square (by decide)) nonnegative
    _ = 2 * size * radius := by ring1
    _ ≤ 2 * (size + 1) * radius := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct sizeBound (by decide)) positive.le
    _ ≤ 2 * (size + 1) * (margin ^ 2 / 64 / (size + 1)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct bound
        (Arithmetic.mul_nonneg_direct (by decide) sizePositive)
    _ = 2 * (margin ^ 2 / 64) := by
      have cancel := Fraction.Field.div_mul_cancel_of_ne (margin ^ 2 / 64) (size + 1) denominator.ne'
      calc
        _ = 2 * ((margin ^ 2 / 64 / (size + 1)) * (size + 1)) := by ring1
        _ = _ := congrArg (fun value : Rational => 2 * value) cancel
    _ ≤ (margin / 4) ^ 2 := square_budget margin

/-- Construct a centered native box about the same original interior point.

Only the missing finite clearance is computed. The original point and
supplied inverse coefficient cache remain the center and bound owners;
no chart, inverse rational map or coverage procedure is reconstructed.
-/
def interiorBox (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) : Box :=
  Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩
    (interiorRadius data interior inverseMatrix) (interiorRadius_positive data interior inverseMatrix).le

/-- The complete native box retains the original point and computed radius with any valid endpoint proof. -/
theorem interiorBox_factory (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (nonnegative : 0 ≤ interiorRadius data interior inverseMatrix) :
    interiorBox data interior inverseMatrix =
      Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩
        (interiorRadius data interior inverseMatrix) nonnegative := by rfl

/-- The retained interior point lies strictly inside its native box. -/
theorem interiorBox_center (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) :
    (interiorBox data interior inverseMatrix).StrictContains ⟨interior.point.x, interior.point.y⟩ := by
  have positive := interiorRadius_positive data interior inverseMatrix
  have lower (coordinate : Rational) : coordinate - interiorRadius data interior inverseMatrix < coordinate :=
    (Arithmetic.sub_lt_sub_left_direct positive coordinate).trans_eq (by ring1)
  have upper (coordinate : Rational) : coordinate < coordinate + interiorRadius data interior inverseMatrix :=
    (show coordinate = coordinate + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct positive coordinate)
  exact ⟨lower _, upper _, lower _, upper _⟩


variable {nonzero : data.area ≠ 0} {originalMatrix : Matrix.Invertible Rational}
  (matrixOriginal : originalMatrix = matrix data nonzero) {linear inverse : RationalMap}
  (linearOriginal : linear = RationalMap.Affine.ofMatrix originalMatrix.matrix (data.points 0))
  (inverseOriginal : inverse = RationalMap.Affine.ofMatrix originalMatrix.inverse.matrix
    (transform originalMatrix.inverse.matrix (Point.Vector.opposite (data.points 0))))

include matrixOriginal linearOriginal in
/-- The same retained affine map sends the original positive coordinate pair to its original native point. -/
theorem interior_linear (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) :
    linear.eval ⟨interior.secondWeight, interior.thirdWeight⟩ = interior.point := by
  have first : interior.firstEntry.value = 1 - interior.secondEntry.value - interior.thirdEntry.value := by
    calc
      _ = (interior.firstWeight + interior.secondWeight + interior.thirdWeight) -
        interior.secondWeight - interior.thirdWeight := by ring1
      _ = _ := congrArg (fun value : Rational => value - interior.secondWeight - interior.thirdWeight)
        interior.normalized
  rewrite [linearOriginal, RationalMap.Affine.eval, matrixOriginal, matrix_value, interior.point_eq, first]
  apply Point.ext <;>
    dsimp only [Point.Affine.translationPoint, transform, displacement, Point.Affine.affineCombinationThree] <;>
    ring1

include matrixOriginal linearOriginal inverseOriginal in
/-- The supplied original affine inverse reads the same retained positive barycentric coordinates. -/
theorem interior_inverse (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) :
    inverse.eval interior.point = ⟨interior.secondWeight, interior.thirdWeight⟩ := by
  rewrite [← interior_linear data matrixOriginal linearOriginal interior, linearOriginal, inverseOriginal]
  exact RationalMap.Affine.inverse_after originalMatrix (data.points 0) _

include matrixOriginal linearOriginal inverseOriginal in
/-- Native box membership gives four bounds on the same original affine inverse coordinate.

The displacement is transported through the supplied original affine
inverse and its exact coefficient equation. The native point is retained;
the auxiliary coordinate square supplies a bound rather than a new chart.
-/
theorem interiorBox_inverse_bounds
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (point : Point Rational) (inside : (interiorBox data interior inverseMatrix).Contains ⟨point.x, point.y⟩) :
    let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
    interior.secondWeight - margin / 4 ≤ (inverse.eval point).x ∧
      (inverse.eval point).x ≤ interior.secondWeight + margin / 4 ∧
      interior.thirdWeight - margin / 4 ≤ (inverse.eval point).y ∧
      (inverse.eval point).y ≤ interior.thirdWeight + margin / 4 := by
  dsimp only
  let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
  let size := inverseMatrix.a ^ 2 + inverseMatrix.b ^ 2 + inverseMatrix.c ^ 2 + inverseMatrix.d ^ 2
  let radius := interiorRadius data interior inverseMatrix
  have marginPositive := margin_positive data interior
  have quarterPositive : 0 < margin / 4 := Field.div_pos_direct marginPositive (by decide)
  have native := Square.Centered.centeredSquare_normSq_sub_center_le
    ⟨interior.point.x, interior.point.y⟩ (interiorRadius_positive data interior inverseMatrix).le inside
  change (point.x - interior.point.x) ^ 2 + (point.y - interior.point.y) ^ 2 ≤ 2 * radius ^ 2 at native
  have variation := RationalMap.Affine.transform_displacement originalMatrix.inverse.matrix
    (transform originalMatrix.inverse.matrix (Point.Vector.opposite (data.points 0))) inverseOriginal
    interior.point point
  rewrite [← inverseMatrixOriginal, interior_inverse data matrixOriginal linearOriginal inverseOriginal interior]
    at variation
  have reading := congrArg (fun value : Point Rational => value.x ^ 2 + value.y ^ 2) variation
  have transformed := Point.Vector.transform_normSq_le inverseMatrix (displacement interior.point point)
  have errorBound : ((inverse.eval point).x - interior.secondWeight) ^ 2 +
      ((inverse.eval point).y - interior.thirdWeight) ^ 2 ≤ (margin / 4) ^ 2 := by
    calc
      _ = (transform inverseMatrix (displacement interior.point point)).x ^ 2 +
          (transform inverseMatrix (displacement interior.point point)).y ^ 2 := reading.symm
      _ ≤ size * ((point.x - interior.point.x) ^ 2 + (point.y - interior.point.y) ^ 2) := transformed
      _ ≤ size * (2 * radius ^ 2) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct native (size_nonnegative inverseMatrix)
      _ ≤ (margin / 4) ^ 2 := radius_budget data interior inverseMatrix
  have firstSquare : ((inverse.eval point).x - interior.secondWeight) ^ 2 ≤ (margin / 4) ^ 2 :=
    ((show ((inverse.eval point).x - interior.secondWeight) ^ 2 =
      ((inverse.eval point).x - interior.secondWeight) ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _)
          (Arithmetic.sq_nonneg_direct ((inverse.eval point).y - interior.thirdWeight)))).trans errorBound
  have secondSquare : ((inverse.eval point).y - interior.thirdWeight) ^ 2 ≤ (margin / 4) ^ 2 :=
    ((show ((inverse.eval point).y - interior.thirdWeight) ^ 2 =
      0 + ((inverse.eval point).y - interior.thirdWeight) ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct ((inverse.eval point).x - interior.secondWeight))
          (Basic.le_refl _))).trans errorBound
  have first := Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le firstSquare
  have second := Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le secondSquare
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (show interior.secondWeight - margin / 4 = -(margin / 4) + interior.secondWeight by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct first.1 interior.secondWeight).trans_eq (by ring1))
  · exact (show (inverse.eval point).x =
      ((inverse.eval point).x - interior.secondWeight) + interior.secondWeight by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct first.2 interior.secondWeight).trans_eq (by ring1))
  · exact (show interior.thirdWeight - margin / 4 = -(margin / 4) + interior.thirdWeight by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct second.1 interior.thirdWeight).trans_eq (by ring1))
  · exact (show (inverse.eval point).y =
      ((inverse.eval point).y - interior.thirdWeight) + interior.thirdWeight by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct second.2 interior.thirdWeight).trans_eq (by ring1))

private theorem positive_coordinates
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) (point : Point Rational)
    (inside : let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
      interior.secondWeight - margin / 4 ≤ point.x ∧ point.x ≤ interior.secondWeight + margin / 4 ∧
        interior.thirdWeight - margin / 4 ≤ point.y ∧ point.y ≤ interior.thirdWeight + margin / 4) :
    0 < 1 - point.x - point.y ∧ 0 < point.x ∧ 0 < point.y := by
  dsimp only at inside
  let margin := min interior.firstWeight (min interior.secondWeight interior.thirdWeight)
  let quarter := margin / 4
  have marginPositive := margin_positive data interior
  have quarterPositive : 0 < quarter := Field.div_pos_direct marginPositive (by decide)
  have cancelled : quarter * 4 = margin := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have twicePositive : 0 < quarter + quarter :=
    (Arithmetic.add_lt_add_direct quarterPositive quarterPositive).trans_eq (by ring1)
  have twiceLess : quarter + quarter < margin := by
    calc
      _ = (quarter + quarter) + 0 := by ring1
      _ < (quarter + quarter) + (quarter + quarter) :=
        Arithmetic.add_lt_add_left_direct twicePositive _
      _ = quarter * 4 := by ring1
      _ = margin := cancelled
  have quarterLess : quarter < margin :=
    ((show quarter = quarter + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct quarterPositive quarter)).trans twiceLess
  have firstBound : margin ≤ interior.firstWeight := Basic.min_le_left _ _
  have secondBound : margin ≤ interior.secondWeight := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have thirdBound : margin ≤ interior.thirdWeight := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have xPositive : 0 < point.x :=
    ((show (0 : Rational) = interior.secondWeight - interior.secondWeight by ring1).trans_lt
      (Arithmetic.sub_lt_sub_left_direct (quarterLess.trans_le secondBound) interior.secondWeight)).trans_le inside.1
  have yPositive : 0 < point.y :=
    ((show (0 : Rational) = interior.thirdWeight - interior.thirdWeight by ring1).trans_lt
      (Arithmetic.sub_lt_sub_left_direct (quarterLess.trans_le thirdBound) interior.thirdWeight)).trans_le
        inside.2.2.1
  have sumLess : point.x + point.y < 1 :=
    (Arithmetic.add_le_add_direct inside.2.1 inside.2.2.2).trans_lt (by
      calc
        _ = interior.secondWeight + interior.thirdWeight + (quarter + quarter) := by ring1
        _ < interior.secondWeight + interior.thirdWeight + interior.firstWeight :=
          Arithmetic.add_lt_add_left_direct (twiceLess.trans_le firstBound) _
        _ = interior.firstWeight + interior.secondWeight + interior.thirdWeight := by ring1
        _ = 1 := interior.normalized)
  exact ⟨((show (0 : Rational) = 1 - 1 by ring1).trans_lt
    (Arithmetic.sub_lt_sub_left_direct sumLess 1)).trans_eq (by ring1), xPositive, yPositive⟩

include matrixOriginal linearOriginal inverseOriginal in
/-- Every native neighborhood point has positive coordinates in the same original parent triangle.

The existing inverse supplies its affine coordinate, while the existing
linear map recovers the original native point. The witness adopts that
point exactly and retains the original FaceData vertices.
-/
theorem interiorBox_strict
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (point : Point Rational) (inside : (interiorBox data interior inverseMatrix).Contains ⟨point.x, point.y⟩) :
    ∃ parent : InteriorPoint (data.points 0) (data.points 1) (data.points 2), parent.point = point := by
  have bounds := interiorBox_inverse_bounds data matrixOriginal linearOriginal inverseOriginal interior
    inverseMatrix inverseMatrixOriginal point inside
  have positive := positive_coordinates data interior (inverse.eval point) bounds
  have recovered : linear.eval (inverse.eval point) = point := by
    rewrite [linearOriginal, inverseOriginal]
    exact RationalMap.Affine.after_inverse originalMatrix (data.points 0) point
  refine ⟨⟨⟨1 - (inverse.eval point).x - (inverse.eval point).y, positive.1⟩,
    ⟨(inverse.eval point).x, positive.2.1⟩, ⟨(inverse.eval point).y, positive.2.2⟩,
    by ring1, point, ?_⟩, rfl⟩
  exact recovered.symm.trans (by
    rewrite [linearOriginal, RationalMap.Affine.eval, matrixOriginal, matrix_value]
    apply Point.ext <;>
      dsimp only [Point.Affine.affineCombinationThree, Point.Affine.translationPoint, transform, displacement] <;>
      ring1)


/-- Reading the retained native box's upper endpoint recovers its original computed clearance. -/
theorem interiorBox_radius
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) (inverseMatrix : Matrix Rational) :
    (interiorBox data interior inverseMatrix).xUpper - interior.point.x = interiorRadius data interior inverseMatrix
      := by
  change (interior.point.x + interiorRadius data interior inverseMatrix) - interior.point.x = _
  ring1

/-- Compute a native-ray step radius from the same saved box's endpoint and the original native direction.

The already materialized box supplies its clearance through a getter.
No parent weight minimum or affine coefficient bound is recomputed; the
native direction determines only the finite squared-speed payment.
-/
def interiorRayRadius (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (saved : Box) (direction : Point Rational) : Rational :=
  let radius := saved.xUpper - interior.point.x
  min 1 (radius ^ 2 / (direction.x ^ 2 + direction.y ^ 2 + 1))

/-- The whole native-ray factory reads the same original center, saved box and direction. -/
theorem interiorRayRadius_factory
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (saved : Box) (direction : Point Rational) :
    interiorRayRadius data interior saved direction =
      let radius := saved.xUpper - interior.point.x
      min 1 (radius ^ 2 / (direction.x ^ 2 + direction.y ^ 2 + 1)) := by rfl

variable (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
  (inverseMatrix : Matrix Rational) (saved : Box) (savedOriginal : saved = interiorBox data interior inverseMatrix)
  (direction : Point Rational)

include savedOriginal in
/-- A saved original native neighborhood gives a positive step radius for every native direction. -/
theorem interiorRayRadius_positive : 0 < interiorRayRadius data interior saved direction := by
  have actual : saved.xUpper - interior.point.x = interiorRadius data interior inverseMatrix :=
    (congrArg (fun box : Box => box.xUpper - interior.point.x) savedOriginal).trans
      (interiorBox_radius data interior inverseMatrix)
  have radiusPositive := (interiorRadius_positive data interior inverseMatrix).trans_eq actual.symm
  have speedNonnegative := sum_nonnegative (Arithmetic.sq_nonneg_direct direction.x)
    (Arithmetic.sq_nonneg_direct direction.y)
  have speedPositive : 0 < direction.x ^ 2 + direction.y ^ 2 + 1 :=
    speedNonnegative.trans_lt ((show direction.x ^ 2 + direction.y ^ 2 =
      (direction.x ^ 2 + direction.y ^ 2) + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) _))
  change 0 < min 1 (_ ^ 2 / _)
  exact Basic.lt_min (by decide) (Field.div_pos_direct
    ((Arithmetic.mul_pos_direct radiusPositive radiusPositive).trans_eq (by ring1)) speedPositive)

include savedOriginal in
/-- Every sufficiently short original native-ray sample lies in the same saved native neighborhood.

The ray's exact original point formula is retained. Squared speed and the
saved clearance give a finite step bound, including the zero direction;
no unit-coordinate ray, derivative or physical chart is substituted.
-/
theorem interiorRay_inside (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time =
      ⟨interior.point.x + time * direction.x, interior.point.y + time * direction.y⟩)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ interiorRayRadius data interior saved direction) :
    saved.Contains ⟨(ray time).x, (ray time).y⟩ := by
  let radius := saved.xUpper - interior.point.x
  let speed := direction.x ^ 2 + direction.y ^ 2
  have radiusOriginal : radius = interiorRadius data interior inverseMatrix :=
    (congrArg (fun box : Box => box.xUpper - interior.point.x) savedOriginal).trans
      (interiorBox_radius data interior inverseMatrix)
  have radiusPositive : 0 < radius :=
    (interiorRadius_positive data interior inverseMatrix).trans_eq radiusOriginal.symm
  have speedNonnegative : 0 ≤ speed := sum_nonnegative (Arithmetic.sq_nonneg_direct direction.x)
    (Arithmetic.sq_nonneg_direct direction.y)
  have speedPositive : 0 < speed + 1 := speedNonnegative.trans_lt ((show speed = speed + 0 by ring1).trans_lt
    (Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) speed))
  have one : time ≤ 1 := bounded.trans (show interiorRayRadius data interior saved direction ≤ 1 from
    Basic.min_le_left _ _)
  have square : time ^ 2 ≤ time :=
    (show time ^ 2 = time * time by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct one nonnegative).trans_eq (by ring1))
  have speedBound : speed ≤ speed + 1 := (show speed = speed + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl speed) (by decide : (0 : Rational) ≤ 1))
  have budget : time ≤ radius ^ 2 / (speed + 1) :=
    bounded.trans (show interiorRayRadius data interior saved direction ≤ radius ^ 2 / (speed + 1) from
      Basic.min_le_right _ _)
  have errorBound : speed * time ^ 2 ≤ radius ^ 2 := by
    calc
      speed * time ^ 2 ≤ speed * time :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct square speedNonnegative
      _ ≤ (speed + 1) * time := Arithmetic.mul_le_mul_of_nonneg_right_direct speedBound nonnegative
      _ ≤ (speed + 1) * (radius ^ 2 / (speed + 1)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct budget speedPositive.le
      _ = (radius ^ 2 / (speed + 1)) * (speed + 1) := by ring1
      _ = radius ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ speedPositive.ne'
  have actual : Data.Gaussian.Norm.Basic.normSq
      ((⟨(ray time).x, (ray time).y⟩ : Data.Gaussian.Basic.Canonical) -
        ⟨interior.point.x, interior.point.y⟩) ≤ radius ^ 2 := by
    rewrite [rayOriginal time]
    change ((interior.point.x + time * direction.x) - interior.point.x) ^ 2 +
      ((interior.point.y + time * direction.y) - interior.point.y) ^ 2 ≤ radius ^ 2
    exact (show _ = speed * time ^ 2 by ring1).trans_le errorBound
  have inside : (Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩ radius
      radiusPositive.le).Contains ⟨(ray time).x, (ray time).y⟩ :=
    Square.Centered.centeredBox_contains_of_normSq_sub_le radiusPositive.le actual
  have transport (first last : Rational) (same : first = last)
      (firstNonnegative : 0 ≤ first) (lastNonnegative : 0 ≤ last) :
      Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩ first firstNonnegative =
        Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩ last lastNonnegative := by
    cases same
    rfl
  have same := transport radius (interiorRadius data interior inverseMatrix) radiusOriginal radiusPositive.le
    (interiorRadius_positive data interior inverseMatrix).le
  have originalInside : (interiorBox data interior inverseMatrix).Contains ⟨(ray time).x, (ray time).y⟩ := by
    change (Square.Centered.Affine.centeredSquare ⟨interior.point.x, interior.point.y⟩
      (interiorRadius data interior inverseMatrix) (interiorRadius_positive data interior inverseMatrix).le).Contains
        ⟨(ray time).x, (ray time).y⟩
    exact same ▸ inside
  exact savedOriginal.symm ▸ originalInside

end InteriorNeighborhood

section ChildGates

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Fin

variable (data : FaceData) {nonzero : data.area ≠ 0} {originalMatrix : Matrix.Invertible Rational}
  (matrixOriginal : originalMatrix = matrix data nonzero) {linear inverse : RationalMap}
  (linearOriginal : linear = RationalMap.Affine.ofMatrix originalMatrix.matrix (data.points 0))
  (inverseOriginal : inverse = RationalMap.Affine.ofMatrix originalMatrix.inverse.matrix
    (transform originalMatrix.inverse.matrix (Point.Vector.opposite (data.points 0))))

include matrixOriginal linearOriginal inverseOriginal in
/-- The native neighborhood witness retains the same old inverse coordinate as its exact positive weights. -/
theorem interiorBox_coordinates
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (native : Point Rational) (inside : (interiorBox data interior inverseMatrix).Contains ⟨native.x, native.y⟩) :
    ∃ parent : InteriorPoint (data.points 0) (data.points 1) (data.points 2),
      parent.point = native ∧
      parent.firstWeight = 1 - (inverse.eval native).x - (inverse.eval native).y ∧
      parent.secondWeight = (inverse.eval native).x ∧ parent.thirdWeight = (inverse.eval native).y := by
  obtain ⟨parent, pointOriginal⟩ := interiorBox_strict data matrixOriginal linearOriginal inverseOriginal
    interior inverseMatrix inverseMatrixOriginal native inside
  have coordinates := interior_inverse data matrixOriginal linearOriginal inverseOriginal parent
  rewrite [pointOriginal] at coordinates
  have second := (congrArg (fun point : Point Rational => point.x) coordinates).symm
  have third := (congrArg (fun point : Point Rational => point.y) coordinates).symm
  change parent.secondWeight = (inverse.eval native).x at second
  change parent.thirdWeight = (inverse.eval native).y at third
  refine ⟨parent, pointOriginal, ?_, second, third⟩
  calc
    _ = (parent.firstWeight + parent.secondWeight + parent.thirdWeight) -
        parent.secondWeight - parent.thirdWeight := by ring1
    _ = 1 - (inverse.eval native).x - (inverse.eval native).y := by
      rewrite [parent.normalized, second, third]
      rfl

include matrixOriginal linearOriginal inverseOriginal in
/-- Weak native center-ray gates give the actual original numbered child-region witness.

The saved inverse and neighborhood evidence supply genuine positive
parent weights. Cyclic rotations reuse the same point and original child
numbering, including both weak boundary gates and their ties.
-/
theorem interiorBox_child_contains
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (native : Point Rational) (inside : (interiorBox data interior inverseMatrix).Contains ⟨native.x, native.y⟩)
    (orientation : 0 < data.area) (position : Fin 3)
    (initial : 0 ≤ positionDeterminant (displacement interior.point (data.points position))
      (displacement interior.point native))
    (terminal : 0 ≤ positionDeterminant (displacement interior.point native)
      (displacement interior.point (data.points (Corner.nextPosition position)))) :
    interior.ChildContains native position := by
  obtain ⟨parent, pointOriginal, weights⟩ := interiorBox_coordinates data matrixOriginal linearOriginal
    inverseOriginal interior inverseMatrix inverseMatrixOriginal native inside
  rewrite [← pointOriginal] at initial terminal ⊢
  rcases Cases.three position with rfl | rfl | rfl
  · exact interior.first_child_contains_of_gates parent orientation initial terminal
  · have cyclic := orientation.trans_eq (corner_determinant data 1).symm
    exact interior.rotate.first_child_contains_of_gates parent.rotate cyclic initial terminal
  · have cyclic := orientation.trans_eq (corner_determinant data 2).symm
    exact interior.rotate.rotate.first_child_contains_of_gates parent.rotate.rotate cyclic initial terminal

include matrixOriginal linearOriginal inverseOriginal in
/-- Strict native center-ray gates give a positive witness in the same original numbered child.

The returned object is the existing ChildInterior view, at the actual
sample point. Its positivity is derived from the true gate coefficients
and original parent area, not a selected-child or fan premise.
-/
theorem interiorBox_child_interior
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (native : Point Rational) (inside : (interiorBox data interior inverseMatrix).Contains ⟨native.x, native.y⟩)
    (orientation : 0 < data.area) (position : Fin 3)
    (initial : 0 < positionDeterminant (displacement interior.point (data.points position))
      (displacement interior.point native))
    (terminal : 0 < positionDeterminant (displacement interior.point native)
      (displacement interior.point (data.points (Corner.nextPosition position)))) :
    ∃ child : interior.ChildInterior position, child.point = native := by
  obtain ⟨parent, pointOriginal, weights⟩ := interiorBox_coordinates data matrixOriginal linearOriginal
    inverseOriginal interior inverseMatrix inverseMatrixOriginal native inside
  rewrite [← pointOriginal] at initial terminal ⊢
  rcases Cases.three position with rfl | rfl | rfl
  · obtain ⟨child, actual⟩ := interior.first_child_interior_of_gates parent orientation initial terminal
    exact ⟨child, actual.1⟩
  · have cyclic := orientation.trans_eq (corner_determinant data 1).symm
    obtain ⟨child, actual⟩ := interior.rotate.first_child_interior_of_gates parent.rotate cyclic initial terminal
    exact ⟨child, actual.1⟩
  · have cyclic := orientation.trans_eq (corner_determinant data 2).symm
    obtain ⟨child, actual⟩ := interior.rotate.rotate.first_child_interior_of_gates parent.rotate.rotate
      cyclic initial terminal
    exact ⟨child, actual.1⟩

/-- The two old center-ray gates scale by the actual parameter on the unchanged native affine ray. -/
theorem interiorRay_gate_values
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (direction : Point Rational) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time =
      ⟨interior.point.x + time * direction.x, interior.point.y + time * direction.y⟩)
    (position : Fin 3) (time : Rational) :
    positionDeterminant (displacement interior.point (data.points position))
        (displacement interior.point (ray time)) =
      time * positionDeterminant (displacement interior.point (data.points position)) direction ∧
    positionDeterminant (displacement interior.point (ray time))
        (displacement interior.point (data.points (Corner.nextPosition position))) =
      time * positionDeterminant direction
        (displacement interior.point (data.points (Corner.nextPosition position))) := by
  rewrite [rayOriginal time]
  constructor <;> dsimp only [positionDeterminant, displacement] <;> ring1

include matrixOriginal linearOriginal inverseOriginal in
/-- A short original native ray with weak direction gates belongs to the actual numbered child region. -/
theorem interiorRay_child_contains
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (saved : Box) (savedOriginal : saved = interiorBox data interior inverseMatrix)
    (direction : Point Rational) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time =
      ⟨interior.point.x + time * direction.x, interior.point.y + time * direction.y⟩)
    (time : Rational) (nonnegative : 0 ≤ time)
    (bounded : time ≤ interiorRayRadius data interior saved direction)
    (orientation : 0 < data.area) (position : Fin 3)
    (initial : 0 ≤ positionDeterminant (displacement interior.point (data.points position)) direction)
    (terminal : 0 ≤ positionDeterminant direction
      (displacement interior.point (data.points (Corner.nextPosition position)))) :
    interior.ChildContains (ray time) position := by
  have inside := interiorRay_inside data interior inverseMatrix saved savedOriginal direction ray rayOriginal
    time nonnegative bounded
  have gates := interiorRay_gate_values data interior direction ray rayOriginal position time
  exact interiorBox_child_contains data matrixOriginal linearOriginal inverseOriginal interior inverseMatrix
    inverseMatrixOriginal (ray time) (Eq.mp
      (congrArg (fun box : Box => box.Contains ⟨(ray time).x, (ray time).y⟩) savedOriginal) inside)
    orientation position ((Arithmetic.mul_nonneg_direct nonnegative initial).trans_eq gates.1.symm)
      ((Arithmetic.mul_nonneg_direct nonnegative terminal).trans_eq gates.2.symm)

include matrixOriginal linearOriginal inverseOriginal in
/-- Positive short time and strict direction gates give the original child's genuine strict interior. -/
theorem interiorRay_child_interior
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2))
    (inverseMatrix : Matrix Rational) (inverseMatrixOriginal : inverseMatrix = originalMatrix.inverse.matrix)
    (saved : Box) (savedOriginal : saved = interiorBox data interior inverseMatrix)
    (direction : Point Rational) (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time =
      ⟨interior.point.x + time * direction.x, interior.point.y + time * direction.y⟩)
    (time : Rational) (positive : 0 < time)
    (bounded : time ≤ interiorRayRadius data interior saved direction)
    (orientation : 0 < data.area) (position : Fin 3)
    (initial : 0 < positionDeterminant (displacement interior.point (data.points position)) direction)
    (terminal : 0 < positionDeterminant direction
      (displacement interior.point (data.points (Corner.nextPosition position)))) :
    ∃ child : interior.ChildInterior position, child.point = ray time := by
  have inside := interiorRay_inside data interior inverseMatrix saved savedOriginal direction ray rayOriginal
    time positive.le bounded
  have gates := interiorRay_gate_values data interior direction ray rayOriginal position time
  exact interiorBox_child_interior data matrixOriginal linearOriginal inverseOriginal interior inverseMatrix
    inverseMatrixOriginal (ray time) (Eq.mp
      (congrArg (fun box : Box => box.Contains ⟨(ray time).x, (ray time).y⟩) savedOriginal) inside)
    orientation position ((Arithmetic.mul_pos_direct positive initial).trans_eq gates.1.symm)
      ((Arithmetic.mul_pos_direct positive terminal).trans_eq gates.2.symm)

end ChildGates

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry
open Purelib.Geometry.Surfaces.Atlas (CellCoverage CellImages)

variable {faceCount : Nat} (inputs : Fin faceCount → FaceData)
  {nonzero : ∀ face, (inputs face).area ≠ 0} {matrices : Fin faceCount → Matrix.Invertible Rational}
  (matricesOriginal : ∀ face, matrices face = matrix (inputs face) (nonzero face))
  {linearMaps inverseMaps regionMaps : Fin faceCount → RationalMap}
  (linearMapsOriginal : ∀ face,
    linearMaps face = RationalMap.Affine.ofMatrix (matrices face).matrix ((inputs face).points 0))
  (inverseMapsOriginal : ∀ face, inverseMaps face = RationalMap.Affine.ofMatrix
    (matrices face).inverse.matrix (transform (matrices face).inverse.matrix (opposite ((inputs face).points 0))))
  (regionMapsOriginal : ∀ face, regionMaps face = Triangles.Radial.ofAffine (linearMaps face))

/-- Original radial inverses cover every point of each specified native face triangle.

The active word retains the original face indices. Each preimage uses the
supplied original inverse map once and keeps the closed-square convention
at the collapsed first vertex, without requesting an inverse radial Jacobian.
-/
def cellCoverage (word : List (Fin faceCount)) (active : ∀ face, face ∈ word) :
    CellCoverage (fun _ point => point)
      (fun face point => Triangles.LiesOnTriangle point
        ((inputs face).points 0) ((inputs face).points 1) ((inputs face).points 2))
      (fun face => face) (fun _ => Rational.Box.unit) regionMaps word :=
  fun face point inside =>
    let parameter := Triangles.Radial.affineCoordinates (inverseMaps face) point
    let covered := covers (inputs face) (matricesOriginal face) (linearMapsOriginal face)
      (inverseMapsOriginal face) (regionMapsOriginal face) point inside
    ⟨face, parameter, active face, rfl, ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1⟩,
      defined (inputs face) (linearMapsOriginal face) (regionMapsOriginal face) parameter, covered.2.2.2.2⟩

/-- The finite radial coverage retains its exact original face and saved-inverse parameter. -/
theorem cellCoverage_original (word : List (Fin faceCount)) (active : ∀ face, face ∈ word)
    (face : Fin faceCount) (point : Point Rational)
    (inside : Triangles.LiesOnTriangle point
      ((inputs face).points 0) ((inputs face).points 1) ((inputs face).points 2)) :
    (cellCoverage inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      word active face point inside).1 = face ∧
    (cellCoverage inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
      word active face point inside).2.val = Triangles.Radial.affineCoordinates (inverseMaps face) point :=
  ⟨rfl, rfl⟩

include matricesOriginal linearMapsOriginal regionMapsOriginal in
/-- Each active original radial cell maps its whole closed square into its same specified face triangle. -/
theorem cellImages (word : List (Fin faceCount)) :
    CellImages (fun _ point => point)
      (fun face point => Triangles.LiesOnTriangle point
        ((inputs face).points 0) ((inputs face).points 1) ((inputs face).points 2))
      (fun face => face) (fun _ => Rational.Box.unit) regionMaps word := by
  intro face _ parameter inside
  exact ⟨defined (inputs face) (linearMapsOriginal face) (regionMapsOriginal face) parameter,
    contains (inputs face) (matricesOriginal face) (linearMapsOriginal face) (regionMapsOriginal face)
      parameter inside.1 inside.2.1 inside.2.2.1 inside.2.2.2⟩

namespace RegionQuery

universe u

open Purelib.Data.List
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- A finite cover selects an original containing triangle and computes its exact bounded radial preimage.

The independent coverage proof ensures the scan succeeds. The original
word determines which containing occurrence is used on a shared boundary.
The selected face, its position in that word and the same original
inverse-map coordinates remain available in the output.
-/
def ofCover (word : List (Fin faceCount)) (point : Point Rational)
    (covered : ∃ face ∈ word, LiesOnTriangle point ((inputs face).points 0)
      ((inputs face).points 1) ((inputs face).points 2)) :
    (selected : Search.Occurrence (fun face =>
      LiesOnTriangle point ((inputs face).points 0) ((inputs face).points 1) ((inputs face).points 2)) word) ×
    {retained : RegionQuery regionMaps (fun _ localPoint => localPoint) point // retained.1 = selected.entry} :=
  let accepts (face : Fin faceCount) := LiesOnTriangle point ((inputs face).points 0)
    ((inputs face).points 1) ((inputs face).points 2)
  let decisions (face : Fin faceCount) : Decidable (accepts face) :=
    match LiesOnTriangle.decideMembership point ((inputs face).points 0)
      ((inputs face).points 1) ((inputs face).points 2) with
    | .inside weights => .isTrue weights.contains
    | .outside rejected => .isFalse rejected
  let selected := (Search.firstAccepted accepts decisions word covered).val
  let coordinates := ⟨selected.entry, point, selected.accepted, rfl⟩
  ⟨selected, regionAt inputs matricesOriginal linearMapsOriginal inverseMapsOriginal regionMapsOriginal
    (fun _ localPoint => localPoint) coordinates, rfl⟩

/-- Adopt a completed original radial query with its same face, parameter and physical image.

The original radial factory proves the additional denominator-domain
certificate. No native selector or inverse-map computation is repeated.
-/
def cellPreimage {Ambient : Type u} (positions : Fin faceCount → Point Rational → Ambient)
    {ambient : Ambient} (saved : RegionQuery regionMaps positions ambient)
    (word : List (Fin faceCount)) (active : ∀ face, face ∈ word) :
    Surfaces.Atlas.CellPreimage positions (fun face => face) (fun _ => Rational.Box.unit)
      regionMaps word saved.1 ambient :=
  ⟨saved.1, saved.2.val, active saved.1, rfl, saved.2.property.1,
    defined (inputs saved.1) (linearMapsOriginal saved.1) (regionMapsOriginal saved.1) saved.2.val,
    saved.2.property.2⟩

/-- The completed-query adopter returns the exact saved face and parameter. -/
theorem cellPreimage_original {Ambient : Type u} (positions : Fin faceCount → Point Rational → Ambient)
    {ambient : Ambient} (saved : RegionQuery regionMaps positions ambient)
    (word : List (Fin faceCount)) (active : ∀ face, face ∈ word) :
    (cellPreimage inputs linearMapsOriginal regionMapsOriginal positions saved word active).1 = saved.1 ∧
      (cellPreimage inputs linearMapsOriginal regionMapsOriginal positions saved word active).2.val = saved.2.val :=
  ⟨rfl, rfl⟩

end RegionQuery

end Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial

end
