module

import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Data.Vector.Basic
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Topology.Surface.Triangulation.Quadrilateral

/-!
# Matrix strips and their connectors

The varying matrix family fixes the original strip images and their
boundary readings. Independently compared connectors provide the local
sewing law and its complete ordered occurrence inventory.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Slot Gluing Incidence)

namespace Strip

/-- The supplied strip coordinates read the actual varying matrix interpolation on the same retained vector.

The horizontal parameter interpolates the frame and the vertical parameter
selects the original matrix family. The vector, family and coefficient
bank remain the exact supplied parents; this view imposes no path reading.
-/
abbrev Realization (matrices : Rational → Matrix2 Rational) (vector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) : Prop :=
  ∀ point, image (coordinates 0) (coordinates 1) point =
    Point.Vector.transform (Matrix2.identityInterpolation (matrices point.im) point.re) vector

/-- The original interpolation image on its zero coordinate is the same supplied vector.

The actual polynomial image and matrix-family realization remain supplied.
Only the original identity-interpolation law is used after specializing
the true image equation at the retained parameter point.
-/
theorem reference_image {coordinates : VectorData (Sparse Rational 2) 2}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates) (point : Canonical) (zero : point.re = 0) :
    image (coordinates 0) (coordinates 1) point = vector := by
  have actual := original point
  rewrite [zero, Matrix2.identityInterpolation_zero] at actual
  exact actual.trans (Point.Vector.transform_identity vector)

/-- A true whole-strip coefficient budget gives the retained coordinate bank its actual squared image floor.

The same matrix family, vector and polynomial realization remain inputs.
The original unit-interpolation norm estimate is specialized pointwise;
no scanner, grid or desired winding relation is constructed or assumed.
-/
theorem image_floor {box : Box} {coordinates : VectorData (Sparse Rational 2) 2}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
    (bounded : ∀ point, box.Contains point →
      ((matrices point.im).a - 1) ^ 2 + (matrices point.im).b ^ 2 + (matrices point.im).c ^ 2 +
        ((matrices point.im).d - 1) ^ 2 ≤ 1 / 4) :
    ImageFloor (coordinates 0) (coordinates 1) box ((vector.x ^ 2 + vector.y ^ 2) / 4) := by
  intro point inside
  have paid := Matrix2.identityInterpolation_normSq_quarter (matrices point.im) vector point.re
    ⟨afterZero.trans inside.1, inside.2.1.trans beforeOne⟩ (bounded point inside)
  have actual := congrArg (fun target : Point Rational => target.x ^ 2 + target.y ^ 2) (original point)
  exact paid.trans_eq actual.symm

/-- Construct the original physical strip from genuine uniform bounds on its retained varying frame family.

The original vector and its cached squared floor are retained. True matrix
displacement bounds derive the whole-strip pivot budget, so the existing
constructor produces its six actual paths, independent comparisons and
reverse diagonal. Neither a winding nor a cancellation is supplied.
-/
def prepare (box : Box) (matrices : Rational → Matrix2 Rational) (vector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrices vector coordinates)
    (floor : Rational) (floor_eq : floor = vector.x ^ 2 + vector.y ^ 2) (positive : 0 < floor)
    (initial : box.xLower = 0) (terminal : box.xUpper ≤ 1) (budget : Rational)
    (bounded : ∀ point, box.Contains point →
      ((matrices point.im).a - 1) ^ 2 + (matrices point.im).b ^ 2 + (matrices point.im).c ^ 2 +
        ((matrices point.im).d - 1) ^ 2 ≤ budget)
    (small : budget < 1 / 4) :
    {retained : LeafData (coordinates 0) (coordinates 1) box floor // retained.vertices = vertices box} :=
  let centerReading : vector = image (coordinates 0) (coordinates 1) (vertices box 0) := by
    have actual := original (vertices box 0)
    have parameter : (vertices box 0).re = 0 :=
      (congrArg Canonical.re (vertices_get box 0)).trans initial
    rewrite [parameter, Matrix2.identityInterpolation_zero] at actual
    exact (actual.trans (Point.Vector.transform_identity vector)).symm
  let near : ∀ point, box.Contains point →
      ((image (coordinates 0) (coordinates 1) point).x - vector.x) ^ 2 +
        ((image (coordinates 0) (coordinates 1) point).y - vector.y) ^ 2 < floor / 4 := by
    intro point inside
    have paid := Matrix2.identityInterpolation_displacement_sq_lt (matrices point.im) vector point.re budget
      ⟨(initial.symm.trans_le inside.1), inside.2.1.trans terminal⟩
      (positive.trans_eq floor_eq) (bounded point inside) small
    have reading := congrArg (fun target : Point Rational =>
      (target.x - vector.x) ^ 2 + (target.y - vector.y) ^ 2) (original point)
    exact (reading.trans_lt paid).trans_eq (congrArg (fun size : Rational => size / 4) floor_eq.symm)
  let retained := ofDisplacement (coordinates 0) (coordinates 1) box vector floor positive
    centerReading floor_eq.le near
  ⟨retained, ofDisplacement_vertices (coordinates 0) (coordinates 1) box vector floor positive
    centerReading floor_eq.le near⟩

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Box.Gaussian

/-- Every retained side path reads the actual varying matrix interpolation on the same supplied vector.

The original leaf's canonical parameter vertices and path-value certificate
are consumed directly. All six original paths and their independent scan
caches remain in their supplied parent; no path or frame is reconstructed.
-/
theorem side_value {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (side : Fin 4) (time : Rational) :
    Path.value (path retained.originalPaths (sideSlot side)) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side) time
      let target := Point.Vector.transform (Matrix2.identityInterpolation (matrices point.im) point.re) vector
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  have actual := Grid.side_value box retained.vertices retained.originalPaths canonical
    retained.law.2.2.1 side time
  exact actual.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1))
    (original _))

/-- The same retained right-side path is the actual matrix-family action at its physical parameter.

Only the true upper horizontal endpoint is required. The vertical interval
and its orientation remain the original supplied box coordinates.
-/
theorem physical_value {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (terminal : box.xUpper = 1) (time : Rational) :
    Path.value (path retained.originalPaths (.boundary ⟨3, by decide⟩)) (1 : Rational) time =
      let target := Point.Vector.transform (matrices (box.yLower + time * (box.yUpper - box.yLower))) vector
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  let point := Affine.line (Corners.sideStart box 1) (Corners.sideFinish box 1 - Corners.sideStart box 1) time
  have pointReading : point = (⟨1, box.yLower + time * (box.yUpper - box.yLower)⟩ : Canonical) := by
    apply Canonical.ext
    · change box.xUpper + (time * (box.xUpper - box.xUpper) - 0 * (box.yUpper - box.yLower)) = 1
      exact (show box.xUpper + (time * (box.xUpper - box.xUpper) -
        0 * (box.yUpper - box.yLower)) = box.xUpper by ring1).trans terminal
    · change box.yLower + (time * (box.yUpper - box.yLower) + 0 * (box.xUpper - box.xUpper)) = _
      ring1
  have actual := side_value original retained canonical 1 time
  have transported := congrArg (fun parameter : Canonical =>
    let target := Point.Vector.transform (Matrix2.identityInterpolation (matrices parameter.im) parameter.re) vector
    (⟨target.x, target.y⟩ : Pair Rational 1)) pointReading
  have finished := congrArg (fun matrix : Matrix2 Rational =>
    let target := Point.Vector.transform matrix vector
    (⟨target.x, target.y⟩ : Pair Rational 1))
    (Matrix2.identityInterpolation_one (matrices (box.yLower + time * (box.yUpper - box.yLower))))
  exact actual.trans (transported.trans finished)

/-- The original left-side path is genuinely constant at its same untransformed vector.

The lower horizontal endpoint is zero, so the actual retained interpolation
matrix is the identity throughout this whole side, independent of the
varying family and the original vertical parameter interval.
-/
theorem reference_value {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) (time : Rational) :
    Path.value (path retained.originalPaths (.boundary ⟨1, by decide⟩)) (1 : Rational) time =
      (⟨vector.x, vector.y⟩ : Pair Rational 1) := by
  let point := Affine.line (Corners.sideStart box 3) (Corners.sideFinish box 3 - Corners.sideStart box 3) time
  have scaleReading : point.re = 0 := by
    change box.xLower + (time * (box.xLower - box.xLower) - 0 * (box.yLower - box.yUpper)) = 0
    exact (show box.xLower + (time * (box.xLower - box.xLower) -
      0 * (box.yLower - box.yUpper)) = box.xLower by ring1).trans initial
  have actual := Grid.side_value box retained.vertices retained.originalPaths canonical
    retained.law.2.2.1 3 time
  exact actual.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1))
    (reference_image original point scaleReading))

/-- Both original endpoint connectors read the actual endpoint frames in their original signed orientation.

The first connector runs from the vector to its lower-end frame image.
The last runs from the upper-end frame image back to the vector. Both
paths and their original scans remain the same supplied leaf occurrences.
-/
theorem connector_value {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) (terminal : box.xUpper = 1)
    (reversed : Bool) (time : Rational) :
    Path.value (path retained.originalPaths (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)))
      (1 : Rational) time =
      let target := Point.Vector.transform
        (Matrix2.identityInterpolation (matrices (if reversed then box.yUpper else box.yLower))
          (if reversed then 1 - time else time)) vector
      (⟨target.x, target.y⟩ : Pair Rational 1) := by
  let side : Fin 4 := if reversed then 2 else 0
  let point := Affine.line (Corners.sideStart box side) (Corners.sideFinish box side - Corners.sideStart box side) time
  have pointReading : point =
      (⟨if reversed then 1 - time else time, if reversed then box.yUpper else box.yLower⟩ : Canonical) := by
    cases reversed with
    | false =>
        apply Canonical.ext
        · change box.xLower + (time * (box.xUpper - box.xLower) - 0 * (box.yLower - box.yLower)) = time
          rewrite [initial, terminal]
          ring1
        · change box.yLower + (time * (box.yLower - box.yLower) + 0 * (box.xUpper - box.xLower)) = box.yLower
          ring1
    | true =>
        apply Canonical.ext
        · change box.xUpper + (time * (box.xLower - box.xUpper) - 0 * (box.yUpper - box.yUpper)) = 1 - time
          rewrite [initial, terminal]
          ring1
        · change box.yUpper + (time * (box.yUpper - box.yUpper) + 0 * (box.xLower - box.xUpper)) = box.yUpper
          ring1
  have transported := congrArg (fun parameter : Canonical =>
    let target := Point.Vector.transform (Matrix2.identityInterpolation (matrices parameter.im) parameter.re) vector
    (⟨target.x, target.y⟩ : Pair Rational 1)) pointReading
  cases reversed with
  | false => exact (side_value original retained canonical 0 time).trans transported
  | true => exact (side_value original retained canonical 2 time).trans transported

/-- A genuine filled strip derives its two-connector telescope and raw boundary normalization in any positive parameter.

The supplied six comparisons concern the same retained leaf paths. Actual
interpolation makes the reference side constant, while the original leaf
incidence derives the complete physical-side turn with both independent
endpoint connector phases. The full cut and raw boundary cancellations
remain attached to those same observations; no balance is supplied.
-/
theorem connector_readings_of_comparisons {box : Box} {coordinates : VectorData (Sparse Rational 2) 2}
    {floor : Rational} {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0)
    {parameter : Rational} (positive : 0 < parameter) (supplied : Comparisons retained.originalPaths parameter) :
    Lifted.compose
      (comparison supplied (.boundary ⟨2, by decide⟩)).traversal.turn
      (comparison supplied (.boundary ⟨3, by decide⟩)).traversal.turn =
        (comparison supplied (.boundary ⟨0, by decide⟩)).traversal.turn.inverse ∧
      boundaryCrossings supplied = 0 ∧
        Purelib.Algebra.FiniteSum.Fin.sumFin
          (fun index => (path retained.originalPaths (.boundary index)).doubledWinding) = 0 := by
  have reference : (comparison supplied (.boundary ⟨1, by decide⟩)).traversal.turn =
      Lifted.zero positive := by
    apply Path.Traversal.turn_of_constant
    intro before after _ _
    have actual := (reference_value original retained canonical initial before).trans
      (reference_value original retained canonical initial after).symm
    apply Pair.ext
    · exact congrArg (fun value : Pair Rational 1 => value.re) actual
    · exact congrArg (fun value : Pair Rational 1 => value.im) actual
  have readings := leaf_readings_of_comparisons retained positive supplied
  have closed := readings.1
  change Lifted.compose
    (comparison supplied (.boundary ⟨0, by decide⟩)).traversal.turn
    (Lifted.compose
      (comparison supplied (.boundary ⟨1, by decide⟩)).traversal.turn
      (Lifted.compose
        (comparison supplied (.boundary ⟨2, by decide⟩)).traversal.turn
        (Lifted.compose
          (comparison supplied (.boundary ⟨3, by decide⟩)).traversal.turn
          (Lifted.zero positive)))) = Lifted.zero positive at closed
  rewrite [reference, Lifted.zero_compose, Lifted.compose_zero] at closed
  refine ⟨?_, readings.2⟩
  apply Lifted.compose_left_cancel
    (comparison supplied (.boundary ⟨0, by decide⟩)).traversal.turn
  exact closed.trans (Lifted.compose_inverse _).symm

/-- A genuinely filled retained strip derives its physical-side turn with both actual endpoint connectors.

Original leaf incidence, diagonal reversal and whole-path coordinate
products give zero boundary. The actual reference side is proved constant
from the supplied interpolation geometry, leaving the two same retained
connector scans and the physical-side scan in their original order.
-/
theorem connector_turn {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) :
    Lifted.compose
      (comparison retained.originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
      (comparison retained.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn =
        (comparison retained.originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn.inverse := by
  exact (connector_readings_of_comparisons original retained canonical initial
    (by decide : (0 : Rational) < 1) retained.originalComparisons).1

/-- The first original connector reads the same actual affine vector-to-frame chord. -/
private theorem connector_affine {box : Box} {coordinates : VectorData (Sparse Rational 2) 2} {floor : Rational}
    {matrices : Rational → Matrix2 Rational} {vector : Point Rational}
    (original : Realization matrices vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) (terminal : box.xUpper = 1)
    (time : Rational) :
    Path.value (path retained.originalPaths (.boundary ⟨2, by decide⟩)) (1 : Rational) time =
      (⟨vector.x + time * ((Point.Vector.transform (matrices box.yLower) vector).x - vector.x),
        vector.y + time * ((Point.Vector.transform (matrices box.yLower) vector).y - vector.y)⟩ : Pair Rational 1) := by
  have actual := connector_value original retained canonical initial terminal false time
  have affine :
      (let target := Point.Vector.transform (Matrix2.identityInterpolation (matrices box.yLower) time) vector
       (⟨target.x, target.y⟩ : Pair Rational 1)) =
      (⟨vector.x + time * ((Point.Vector.transform (matrices box.yLower) vector).x - vector.x),
        vector.y + time * ((Point.Vector.transform (matrices box.yLower) vector).y - vector.y)⟩ : Pair Rational 1) := by
    apply Pair.ext
    all_goals
      dsimp only [Point.Vector.transform, Matrix2.identityInterpolation, Matrix2.add,
        Matrix2.scalarScale, Matrix2.identity]
      ring1
  exact actual.trans affine

section Pairing

variable {firstBox secondBox : Box} {firstCoordinates secondCoordinates : VectorData (Sparse Rational 2) 2}
  {firstFloor secondFloor : Rational} {firstMatrices secondMatrices : Rational → Matrix2 Rational}
  {firstVector secondVector : Point Rational}

/-- Genuine endpoint frame meeting and opposite vectors give inverse full turns for the two original connectors.

Both actual filled leaves retain independent paths, covers, endpoint phases
and coordinate-product certificates. Their whole affine values supply
reversed ray negation, including constant, collinear and axis cases; no
endpoint displacement is substituted for the original complete winding.
-/
theorem connectors_inverse (firstOriginal : Realization firstMatrices firstVector firstCoordinates)
    (secondOriginal : Realization secondMatrices secondVector secondCoordinates)
    (first : LeafData (firstCoordinates 0) (firstCoordinates 1) firstBox firstFloor)
    (second : LeafData (secondCoordinates 0) (secondCoordinates 1) secondBox secondFloor)
    (firstCanonical : first.vertices = vertices firstBox) (secondCanonical : second.vertices = vertices secondBox)
    (firstInitial : firstBox.xLower = 0) (firstTerminal : firstBox.xUpper = 1)
    (secondInitial : secondBox.xLower = 0) (secondTerminal : secondBox.xUpper = 1)
    (meeting : secondMatrices secondBox.yUpper = firstMatrices firstBox.yLower)
    (opposite : secondVector = Point.Vector.opposite firstVector) :
    (comparison second.originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn =
      (comparison first.originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn.inverse := by
  have firstUnit := first.law.2.1 (.boundary ⟨2, by decide⟩)
  have secondUnit := second.law.2.1 (.boundary ⟨0, by decide⟩)
  have real (time : Rational) :
      (path first.originalPaths (.boundary ⟨2, by decide⟩)).realPart.eval time =
        firstVector.x + time *
          ((Point.Vector.transform (firstMatrices firstBox.yLower) firstVector).x - firstVector.x) :=
    congrArg Pair.re (connector_affine firstOriginal first firstCanonical firstInitial firstTerminal time)
  have imaginary (time : Rational) :
      (path first.originalPaths (.boundary ⟨2, by decide⟩)).imagPart.eval time =
        firstVector.y + time *
          ((Point.Vector.transform (firstMatrices firstBox.yLower) firstVector).y - firstVector.y) :=
    congrArg Pair.im (connector_affine firstOriginal first firstCanonical firstInitial firstTerminal time)
  have paths (time : Rational) :
      Path.value (path second.originalPaths (.boundary ⟨0, by decide⟩)) (1 : Rational) time =
        -Path.value (path first.originalPaths (.boundary ⟨2, by decide⟩)) (1 : Rational) (1 - time) := by
    have target := connector_value secondOriginal second secondCanonical secondInitial secondTerminal true time
    have source := connector_value firstOriginal first firstCanonical firstInitial firstTerminal false (1 - time)
    have pointReading := (congrArg₂ (fun matrix vector =>
      Point.Vector.transform (Matrix2.identityInterpolation matrix (1 - time)) vector) meeting opposite).trans
        (Point.Vector.transform_opposite
          (Matrix2.identityInterpolation (firstMatrices firstBox.yLower) (1 - time)) firstVector)
    have pairs := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) pointReading
    exact target.trans (pairs.trans (congrArg (fun reading : Pair Rational 1 => -reading) source).symm)
  exact Winding.Comparison.turn_eq_inverse_of_opposite_affine
    (comparison first.originalComparisons (.boundary ⟨2, by decide⟩))
    (comparison second.originalComparisons (.boundary ⟨0, by decide⟩))
    (⟨firstVector.x, firstVector.y⟩ : Canonical)
    (⟨(Point.Vector.transform (firstMatrices firstBox.yLower) firstVector).x,
      (Point.Vector.transform (firstMatrices firstBox.yLower) firstVector).y⟩ : Canonical)
    real imaginary firstUnit.1 firstUnit.2 secondUnit.1 secondUnit.2 paths _ _
    (leaf_coordinate_products first (.boundary ⟨2, by decide⟩))
    (leaf_coordinate_products second (.boundary ⟨0, by decide⟩))

/-- Two genuinely filled strips with reversed endpoint frames and opposite tangents have inverse physical-side turns.

The actual nonlinear physical paths keep their independent scans and full
winding. Each retained filling first derives its two connector reading;
genuine opposite affine connector geometry then cancels the original
endpoint terms. No physical-path turn or boundary balance is an input.
-/
theorem physical_turn_inverse (firstOriginal : Realization firstMatrices firstVector firstCoordinates)
    (secondOriginal : Realization secondMatrices secondVector secondCoordinates)
    (first : LeafData (firstCoordinates 0) (firstCoordinates 1) firstBox firstFloor)
    (second : LeafData (secondCoordinates 0) (secondCoordinates 1) secondBox secondFloor)
    (firstCanonical : first.vertices = vertices firstBox) (secondCanonical : second.vertices = vertices secondBox)
    (firstInitial : firstBox.xLower = 0) (firstTerminal : firstBox.xUpper = 1)
    (secondInitial : secondBox.xLower = 0) (secondTerminal : secondBox.xUpper = 1)
    (initialMeeting : secondMatrices secondBox.yLower = firstMatrices firstBox.yUpper)
    (terminalMeeting : secondMatrices secondBox.yUpper = firstMatrices firstBox.yLower)
    (opposite : secondVector = Point.Vector.opposite firstVector) :
    (comparison second.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn =
      (comparison first.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn.inverse := by
  let start := (comparison first.originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
  let finish := (comparison first.originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn
  let physical := (comparison first.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
  let otherStart := (comparison second.originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
  let otherFinish := (comparison second.originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn
  let otherPhysical := (comparison second.originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
  have firstReading : Lifted.compose start physical = finish.inverse :=
    connector_turn firstOriginal first firstCanonical firstInitial
  have secondReading : Lifted.compose otherStart otherPhysical = otherFinish.inverse :=
    connector_turn secondOriginal second secondCanonical secondInitial
  have firstPair : otherFinish = start.inverse :=
    connectors_inverse firstOriginal secondOriginal first second firstCanonical secondCanonical
      firstInitial firstTerminal secondInitial secondTerminal terminalMeeting opposite
  have reverseVector : firstVector = Point.Vector.opposite secondVector :=
    ((congrArg Point.Vector.opposite opposite).trans (Point.Vector.opposite_opposite firstVector)).symm
  have secondPair : finish = otherStart.inverse :=
    connectors_inverse secondOriginal firstOriginal second first secondCanonical firstCanonical
      secondInitial secondTerminal firstInitial firstTerminal initialMeeting.symm reverseVector
  have finishReading : finish.inverse = otherStart :=
    (congrArg Lifted.inverse secondPair).trans (Lifted.inverse_inverse otherStart)
  have startReading : otherFinish.inverse = start :=
    (congrArg Lifted.inverse firstPair).trans (Lifted.inverse_inverse start)
  have joined : Lifted.compose (Lifted.compose start physical) otherPhysical = start :=
    (congrArg (fun turn => Lifted.compose turn otherPhysical) (firstReading.trans finishReading)).trans
      (secondReading.trans startReading)
  have cancelled : Lifted.compose physical otherPhysical = Lifted.zero physical.positive := by
    apply Lifted.compose_left_cancel start
    exact (Lifted.compose_assoc start physical otherPhysical).symm.trans
      (joined.trans (Lifted.compose_zero physical.positive start).symm)
  apply Lifted.compose_left_cancel physical
  exact cancelled.trans (Lifted.compose_inverse physical).symm

end Pairing

section Sewing

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} (checked : Incidence gluing)
  (boxes : Slot owner → Box) (coordinates : Slot owner → VectorData (Sparse Rational 2) 2)
  (floors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
  (vectors : Slot owner → Point Rational)
  (retained : ∀ slot, LeafData (coordinates slot 0) (coordinates slot 1) (boxes slot) (floors slot))
  (realized : ∀ slot, Realization (matrices slot) (vectors slot) (coordinates slot))
  (canonical : ∀ slot, (retained slot).vertices = vertices (boxes slot))
  (initial : ∀ slot, (boxes slot).xLower = 0) (terminal : ∀ slot, (boxes slot).xUpper = 1)
  (initialMeeting : ∀ index : Fin owner.internalEdges.length,
    matrices (.interior index true) (boxes (.interior index true)).yLower =
      matrices (.interior index false) (boxes (.interior index false)).yUpper)
  (terminalMeeting : ∀ index : Fin owner.internalEdges.length,
    matrices (.interior index true) (boxes (.interior index true)).yUpper =
      matrices (.interior index false) (boxes (.interior index false)).yLower)
  (opposite : ∀ index : Fin owner.internalEdges.length,
    vectors (.interior index true) = Point.Vector.opposite (vectors (.interior index false)))

include realized canonical initial terminal initialMeeting terminalMeeting opposite

/-- Actual retained filled strips sew their complete physical-side turns to the same checked outer occurrence word.

Each internal pair has genuinely meeting endpoint matrices and opposite
tangent vectors. Its two original fillings derive inverse full turns;
the original incidence permutation then cancels those actual paired
occurrences, preserving their axes, cut phases and complete windings.
-/
theorem physical_turns_sewn :
    let physical := fun slot : Slot owner =>
      (comparison (retained slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
    Lifted.sum (by decide : (0 : Rational) < 1) physical checked.faceOccurrences =
      Lifted.sum (by decide : (0 : Rational) < 1) physical (Slot.boundaryOccurrences owner) := by
  dsimp only
  let physical := fun slot : Slot owner =>
    (comparison (retained slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
  have pairs : ∀ pair ∈ Slot.internalPairs owner,
      Lifted.compose (physical pair.1) (physical pair.2) = Lifted.zero (by decide) := by
    intro pair member
    rcases pair with ⟨first, second⟩
    have shape := Slot.internalPairs_shape first second member
    cases first with
    | boundary index => exact shape.elim
    | interior index reversed =>
        cases reversed with
        | false =>
            cases shape
            have inverse : physical (.interior index true) = (physical (.interior index false)).inverse :=
              physical_turn_inverse (realized (.interior index false)) (realized (.interior index true))
                (retained (.interior index false)) (retained (.interior index true))
                (canonical (.interior index false)) (canonical (.interior index true))
                (initial (.interior index false)) (terminal (.interior index false))
                (initial (.interior index true)) (terminal (.interior index true))
                (initialMeeting index) (terminalMeeting index) (opposite index)
            rewrite [inverse]
            exact Lifted.compose_inverse _
        | true => exact shape.elim
  exact Lifted.sum_sewn_eq (by decide) physical checked.faceOccurrences (Slot.boundaryOccurrences owner)
    (Slot.internalPairs owner) checked.occurrence_permutation pairs

/-- The same finite filled strips derive their outer physical turn with both actual endpoint-connector inventories.

Local original fillings retain initial and reverse-final connector terms.
Genuine internal matrix/tangent geometry and checked occurrence sewing
remove only paired physical sides. The result preserves full signed
turns and derives the inventory without a balance or count hypothesis.
-/
theorem connector_inventory :
    let first := fun slot : Slot owner =>
      (comparison (retained slot).originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
    let last := fun slot : Slot owner =>
      (comparison (retained slot).originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn
    let physical := fun slot : Slot owner =>
      (comparison (retained slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
    Lifted.compose (Lifted.sum (by decide) first checked.faceOccurrences)
      (Lifted.sum (by decide) physical (Slot.boundaryOccurrences owner)) =
        (Lifted.sum (by decide) last checked.faceOccurrences).inverse := by
  dsimp only
  let first := fun slot : Slot owner =>
    (comparison (retained slot).originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
  let last := fun slot : Slot owner =>
    (comparison (retained slot).originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn
  let physical := fun slot : Slot owner =>
    (comparison (retained slot).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn
  have each (slot : Slot owner) : Lifted.compose (first slot) (physical slot) = (last slot).inverse :=
    connector_turn (realized slot) (retained slot) (canonical slot) (initial slot)
  have localInventory := Lifted.sum_congr (by decide : (0 : Rational) < 1) checked.faceOccurrences
    (fun slot => Lifted.compose (first slot) (physical slot)) (fun slot => (last slot).inverse)
    (fun slot _ => each slot)
  have all := (Lifted.sum_compose (by decide) first physical checked.faceOccurrences).symm.trans
    (localInventory.trans (Lifted.inverse_sum (by decide) last checked.faceOccurrences).symm)
  have sewn := physical_turns_sewn checked boxes coordinates floors matrices vectors retained realized
    canonical initial terminal initialMeeting terminalMeeting opposite
  exact (congrArg (fun turn => Lifted.compose (Lifted.sum (by decide) first checked.faceOccurrences) turn)
    sewn).symm.trans all

end Sewing

section Filled

open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- A whole retained image-grid strip derives its physical turn with both independent endpoint connectors.

The original prepared and filled grid, actual four whole-side comparisons
and retained raw reversal remain distinct cached parents. Genuine matrix
interpolation makes the reference side constant; actual leaf incidence
and whole-side geometry derive the complete signed connector identity.
No boundary balance, turn, count or desired source reading is supplied.
-/
theorem filled_connector_turn {box : Box} {coordinates : VectorData (Sparse Rational 2) 2}
    {horizontalBounds verticalBounds : Horner}
  {floor : Rational} {prepared : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds floor}
  (filling : Filled prepared) (proper : box.Proper) (canonical : CanonicalVertices prepared)
  (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
  (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
  (codes : VectorData (List (Fin prepared.leaves.length)) 4)
  (codesOriginal : codes = sideIndices prepared decomposition)
  (slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4)
  (selected : ∀ side, List.Forall₂ (fun code boundary =>
    filling.realization.incidence.slot (boundaryCorner prepared filling.realization.mesh code side) =
      .boundary boundary)
      (codes side) (slots side))
  {firstEdge physicalEdge topEdge rawEdge : PolynomialEdge}
  (first : Comparison firstEdge (1 : Rational)) (physical : Comparison physicalEdge (1 : Rational))
  (top : Comparison topEdge (1 : Rational)) (raw : Comparison rawEdge (1 : Rational))
  (backward : Reversal rawEdge.reverse (1 : Rational))
  (firstUnit : firstEdge.start = 0 ∧ firstEdge.stop = 1)
  (physicalUnit : physicalEdge.start = 0 ∧ physicalEdge.stop = 1)
  (topUnit : topEdge.start = 0 ∧ topEdge.stop = 1) (rawUnit : rawEdge.start = 0 ∧ rawEdge.stop = 1)
  (bottomValue : ∀ time, Path.value firstEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart box 0) (Corners.sideFinish box 0 - Corners.sideStart box 0) time
    let actual := image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1))
  (rightValue : ∀ time, Path.value physicalEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart box 1) (Corners.sideFinish box 1 - Corners.sideStart box 1) time
    let actual := image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1))
  (topValue : ∀ time, Path.value topEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart box 2) (Corners.sideFinish box 2 - Corners.sideStart box 2) time
    let actual := image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1))
  (leftValue : ∀ time, Path.value rawEdge.reverse (1 : Rational) time =
    let point := Affine.line (Corners.sideStart box 3)
      (Corners.sideFinish box 3 - Corners.sideStart box 3) (1 - time)
    let actual := image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1))

    (matrices : Rational → Matrix2 Rational) (vector : Point Rational)
    (realized : Realization matrices vector coordinates) (initial : box.xLower = 0)
    (backwardOriginal : backward = Reversal.ofComparison raw) :
    Lifted.compose first.traversal.turn physical.traversal.turn = top.traversal.turn.inverse := by
  have rawValue (time : Rational) : Path.value rawEdge (1 : Rational) time =
      (⟨vector.x, vector.y⟩ : Pair Rational 1) := by
    let point := Affine.line (Corners.sideStart box 3)
      (Corners.sideFinish box 3 - Corners.sideStart box 3) (1 - time)
    have zero : point.re = 0 := by
      change box.xLower + ((1 - time) * (box.xLower - box.xLower) -
        0 * (box.yLower - box.yUpper)) = 0
      exact (show box.xLower + ((1 - time) * (box.xLower - box.xLower) -
        0 * (box.yLower - box.yUpper)) = box.xLower by ring1).trans initial
    have actual := leftValue time
    exact actual.trans (congrArg (fun target : Point Rational => (⟨target.x, target.y⟩ : Pair Rational 1))
      (reference_image realized point zero))
  have reference : raw.traversal.turn = Lifted.zero (by decide : (0 : Rational) < 1) := by
    apply Path.Traversal.turn_of_constant
    intro before after _ _
    exact (rawValue before).trans (rawValue after).symm
  have actual := Filled.connector_turn filling proper canonical decomposition original codes codesOriginal slots
    selected first physical top raw backward firstUnit physicalUnit topUnit rawUnit
    bottomValue rightValue topValue leftValue backwardOriginal
  have right : Lifted.compose first.traversal.turn
      (Lifted.compose physical.traversal.turn top.traversal.turn) = Lifted.zero (by decide) :=
    actual.trans reference
  apply Lifted.compose_right_cancel _ _ top.traversal.turn
  exact (Lifted.compose_assoc _ _ _).trans (right.trans (Lifted.inverse_compose top.traversal.turn).symm)

end Filled

end Strip

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
