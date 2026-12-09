module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Strip
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Sign.Jump
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Topology.Surface.Triangulation.Quadrilateral

/-!
# Paired frame readings of matrix strips

Actual frame transitions and reflected incidences identify the original
physical readings and supply the connector inventory for a finite word.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Slot Gluing Incidence)

namespace Strip

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Box.Gaussian

section Transition

open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point.Vector

/-- A genuine reversed transition intertwining gives the two retained physical paths their actual phase product.

The transition is expressed in the same quadratic coordinates as the
supplied parameter. The two original matrix families, vectors, polynomial
realizations and filled leaves remain distinct. Actual endpoint reflection
and whole-time matrix intertwining derive the full path relation, including
its opposite-vector sign; no scan, winding or turn relation is an input.
-/
theorem physical_multiple_of_transition {parameter : Rational}
    {firstBox secondBox : Box} {firstCoordinates secondCoordinates : VectorData (Sparse Rational 2) 2}
    {firstFloor secondFloor : Rational} {firstMatrices secondMatrices : Rational → Matrix2 Rational}
    {firstVector secondVector : Point Rational}
    (firstOriginal : Realization firstMatrices firstVector firstCoordinates)
    (secondOriginal : Realization secondMatrices secondVector secondCoordinates)
    (first : LeafData (firstCoordinates 0) (firstCoordinates 1) firstBox firstFloor)
    (second : LeafData (secondCoordinates 0) (secondCoordinates 1) secondBox secondFloor)
    (firstCanonical : first.vertices = vertices firstBox) (secondCanonical : second.vertices = vertices secondBox)
    (firstTerminal : firstBox.xUpper = 1) (secondTerminal : secondBox.xUpper = 1)
    (transition : Matrix2 Rational) (phase : Pair Rational parameter)
    (phaseOriginal : transition = ⟨phase.re, -parameter * phase.im, phase.im, phase.re⟩)
    (origin : Rational)
    (initial : origin - secondBox.yLower = firstBox.yUpper)
    (terminal : origin - secondBox.yUpper = firstBox.yLower)
    (intertwining : ∀ time, Matrix2.mul (secondMatrices time) transition =
      Matrix2.mul transition (firstMatrices (origin - time)))
    (incidence : secondVector = opposite (transform transition firstVector)) (time : Rational) :
    Path.value (path second.originalPaths (.boundary ⟨3, by decide⟩)) parameter time =
      (-phase) * Path.value (path first.originalPaths (.boundary ⟨3, by decide⟩)) parameter (1 - time) := by
  have firstValue (time : Rational) :
      Path.value (path first.originalPaths (.boundary ⟨3, by decide⟩)) parameter time =
        let actual := transform (firstMatrices (firstBox.yLower + time * (firstBox.yUpper - firstBox.yLower)))
          firstVector
        (⟨actual.x, actual.y⟩ : Pair Rational parameter) := by
    have actual := physical_value firstOriginal first firstCanonical firstTerminal time
    apply Pair.ext
    · exact congrArg (fun value : Pair Rational 1 => value.re) actual
    · exact congrArg (fun value : Pair Rational 1 => value.im) actual
  have secondValue (time : Rational) :
      Path.value (path second.originalPaths (.boundary ⟨3, by decide⟩)) parameter time =
        let actual := transform (secondMatrices (secondBox.yLower + time * (secondBox.yUpper - secondBox.yLower)))
          secondVector
        (⟨actual.x, actual.y⟩ : Pair Rational parameter) := by
    have actual := physical_value secondOriginal second secondCanonical secondTerminal time
    apply Pair.ext
    · exact congrArg (fun value : Pair Rational 1 => value.re) actual
    · exact congrArg (fun value : Pair Rational 1 => value.im) actual
  have reflection : firstBox.yLower + (1 - time) * (firstBox.yUpper - firstBox.yLower) =
      origin - (secondBox.yLower + time * (secondBox.yUpper - secondBox.yLower)) := by
    rewrite [← initial, ← terminal]
    ring1
  have action (parameterTime : Rational) : transform (secondMatrices parameterTime) secondVector =
      opposite (transform transition (transform (firstMatrices (origin - parameterTime)) firstVector)) := by
    rewrite [incidence, transform_opposite, ← transform_mul, intertwining, transform_mul]
    rfl
  have phaseValue (value : Point Rational) :
      (⟨(transform transition value).x, (transform transition value).y⟩ : Pair Rational parameter) =
        phase * (⟨value.x, value.y⟩ : Pair Rational parameter) := by
    rewrite [phaseOriginal]
    apply Pair.ext
    all_goals
      dsimp only [transform, Pair.mul_re, Pair.mul_im]
      ring1
  rewrite [firstValue, secondValue, reflection, action]
  let value := transform
    (firstMatrices (origin - (secondBox.yLower + time * (secondBox.yUpper - secondBox.yLower)))) firstVector
  calc
    _ = -(⟨(transform transition value).x, (transform transition value).y⟩ : Pair Rational parameter) := rfl
    _ = -(phase * (⟨value.x, value.y⟩ : Pair Rational parameter)) := congrArg Neg.neg (phaseValue value)
    _ = _ := by
      apply Pair.ext
      all_goals
        dsimp only [Pair.neg_re, Pair.neg_im, Pair.mul_re, Pair.mul_im]
        ring1

/-- Two original physical-side scans read the complete inverse turn and cut correction of a genuine constant transition.

The independent comparisons retain the original leaf occurrences and their
positive common quadratic parameter. Actual reversed matrix intertwining,
vector incidence and transition coordinates derive the whole path product.
Both endpoint branch carries and the signed raw endpoint terms remain in
the conclusion; no scan, turn or count relation is supplied.
-/
theorem physical_readings_of_transition {parameter : Rational}
    {firstBox secondBox : Box} {firstCoordinates secondCoordinates : VectorData (Sparse Rational 2) 2}
    {firstFloor secondFloor : Rational} {firstMatrices secondMatrices : Rational → Matrix2 Rational}
    {firstVector secondVector : Point Rational}
    (firstOriginal : Realization firstMatrices firstVector firstCoordinates)
    (secondOriginal : Realization secondMatrices secondVector secondCoordinates)
    (first : LeafData (firstCoordinates 0) (firstCoordinates 1) firstBox firstFloor)
    (second : LeafData (secondCoordinates 0) (secondCoordinates 1) secondBox secondFloor)
    (firstCanonical : first.vertices = vertices firstBox) (secondCanonical : second.vertices = vertices secondBox)
    (firstTerminal : firstBox.xUpper = 1) (secondTerminal : secondBox.xUpper = 1)
    (source : Winding.Comparison (path first.originalPaths (.boundary ⟨3, by decide⟩)) parameter)
    (image : Winding.Comparison (path second.originalPaths (.boundary ⟨3, by decide⟩)) parameter)
    (transition : Matrix2 Rational) (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0)
    (phaseOriginal : transition = ⟨phase.re, -parameter * phase.im, phase.im, phase.re⟩)
    (origin : Rational)
    (initial : origin - secondBox.yLower = firstBox.yUpper)
    (terminal : origin - secondBox.yUpper = firstBox.yLower)
    (intertwining : ∀ time, Matrix2.mul (secondMatrices time) transition =
      Matrix2.mul transition (firstMatrices (origin - time)))
    (incidence : secondVector = opposite (transform transition firstVector)) :
    image.traversal.turn = source.traversal.turn.inverse ∧
      image.traversal.crossings + source.traversal.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction +
          Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction -
            Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      (path second.originalPaths (.boundary ⟨3, by decide⟩)).doubledWinding =
        -(path first.originalPaths (.boundary ⟨3, by decide⟩)).doubledWinding -
          (Sign.Jump.signJump 1
            ((path second.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval image.interval.lower *
              ((-phase).im *
                (path first.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval
                  source.interval.upper)) : Int) +
          Sign.Jump.signJump 1
            ((path second.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval image.interval.upper *
              ((-phase).im *
                (path first.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval
                  source.interval.lower)) := by
  have firstUnit := first.law.2.1 (.boundary ⟨3, by decide⟩)
  have secondUnit := second.law.2.1 (.boundary ⟨3, by decide⟩)
  have sourceInitial : source.interval.lower = 0 := source.start_eq.trans firstUnit.1
  have sourceTerminal : source.interval.upper = 1 := source.stop_eq.trans firstUnit.2
  have imageInitial : image.interval.lower = 0 := image.start_eq.trans secondUnit.1
  have imageTerminal : image.interval.upper = 1 := image.stop_eq.trans secondUnit.2
  have proper : image.interval.lower < image.interval.upper := by
    rewrite [imageInitial, imageTerminal]
    decide
  have start : 1 - image.interval.lower = source.interval.upper := by
    rewrite [imageInitial, sourceTerminal]
    decide
  have stop : 1 - image.interval.upper = source.interval.lower := by
    rewrite [imageTerminal, sourceInitial]
    decide
  have phaseInverse : phase = -(-phase) := by
    apply Pair.ext
    all_goals
      dsimp only [Pair.neg_re, Pair.neg_im]
      ring1
  have negativeZero : -(0 : Pair Rational parameter) = 0 := by
    apply Pair.ext
    all_goals
      dsimp only [Pair.neg_re, Pair.neg_im, Pair.zero_re, Pair.zero_im]
      decide
  have nonzero : -phase ≠ 0 := by
    intro zero
    exact phaseNonzero (phaseInverse.trans ((congrArg Neg.neg zero).trans negativeZero))
  exact source.reflected_similarity_readings image proper 1 start stop (-phase) nonzero
    (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact physical_multiple_of_transition firstOriginal secondOriginal first second firstCanonical
        secondCanonical firstTerminal secondTerminal transition phase phaseOriginal origin initial terminal
        intertwining incidence time)

end Transition

section FramePairing

open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Two retained filled sides derive their full reflected frame and independently scanned phase readings.

The same leaves, coordinate caches and three supplied comparisons remain
operands. Actual matrix/frame values, genuine mapped-vector incidence and
same-parameter metric isometries derive the signed product internally;
the complete crossing, endpoint-carry and raw corrections are retained.
-/
theorem physical_readings_of_frames
    {firstBox secondBox : Box} {firstCoordinates secondCoordinates : VectorData (Sparse Rational 2) 2}
    {firstFloor secondFloor : Rational} {firstMatrices secondMatrices : Rational → Matrix2 Rational}
    {firstVector secondVector : Point Rational}
    (firstOriginal : Realization firstMatrices firstVector firstCoordinates)
    (secondOriginal : Realization secondMatrices secondVector secondCoordinates)
    (first : LeafData (firstCoordinates 0) (firstCoordinates 1) firstBox firstFloor)
    (second : LeafData (secondCoordinates 0) (secondCoordinates 1) secondBox secondFloor)
    (firstCanonical : first.vertices = vertices firstBox) (secondCanonical : second.vertices = vertices secondBox)
    (firstTerminal : firstBox.xUpper = 1) (secondTerminal : secondBox.xUpper = 1)
    {parameter : Rational} (positive : 0 < parameter)
    (firstComparisons : Comparisons first.originalPaths parameter)
    (secondComparisons : Comparisons second.originalPaths parameter)
    {phaseEdge : PolynomialEdge} (phase : Winding.Comparison phaseEdge parameter)
    (phaseInterval : phase.interval = (comparison secondComparisons (.boundary ⟨3, by decide⟩)).interval) :
    ∀ (sourceForms targetForms : ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Gram Rational)
      (sourceChanges : ∀ time inside, Pair.ParameterMap Rational (sourceForms time inside).determinant parameter)
      (targetChanges : ∀ time inside, Pair.ParameterMap Rational (targetForms time inside).determinant parameter)
      (sourceAxes targetAxes : Rational → Point Rational)
      (sourceFrames : ∀ time inside,
        Gram.Frame (sourceForms time inside) (sourceChanges time inside) (sourceAxes time))
      (targetFrames : ∀ time inside,
        Gram.Frame (targetForms time inside) (targetChanges time inside) (targetAxes time))
      (maps : ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Matrix2.Invertible Rational)
      (isometries : ∀ time inside,
        Gram.Isometry (sourceForms time inside) (targetForms time inside) (maps time inside)),
    (∀ time inside, (sourceChanges time inside).factor =
      (targetChanges time inside).factor * (isometries time inside).factor) →
    ∀ (sourceVectors imageVectors : Rational → Point Rational) (incidenceFactor : Rational → Rational),
    (∀ time inside, imageVectors time = Point.Vector.scale (incidenceFactor time)
      (Point.Vector.transform (maps time inside).matrix (sourceVectors (1 - time)))) →
    ∀ (phaseClearings sourceClearings imageClearings : Rational → Rational),
    (∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < phaseClearings time) →
    (∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < sourceClearings time) →
    (∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < imageClearings time) →
    (∀ time inside, Path.value phaseEdge parameter time =
      Pair.scale (phaseClearings time) (Pair.scale (incidenceFactor time)
        (Pair.scale (sourceFrames time inside).quadrance⁻¹
          ⟨(Point.Vector.transform (targetFrames time inside).map.matrix
            (Point.Vector.transform (maps time inside).matrix (sourceAxes time))).x,
            (Point.Vector.transform (targetFrames time inside).map.matrix
              (Point.Vector.transform (maps time inside).matrix (sourceAxes time))).y⟩))) →
    (∀ time inside,
      Point.Vector.transform
        (firstMatrices (firstBox.yLower + (1 - time) * (firstBox.yUpper - firstBox.yLower))) firstVector =
      Point.Vector.scale (sourceClearings time)
        (Point.Vector.transform (sourceFrames time inside).map.matrix (sourceVectors (1 - time)))) →
    (∀ time inside,
      Point.Vector.transform
        (secondMatrices (secondBox.yLower + time * (secondBox.yUpper - secondBox.yLower))) secondVector =
      Point.Vector.scale (imageClearings time)
        (Point.Vector.transform (targetFrames time inside).map.matrix (imageVectors time))) →
    let source := comparison firstComparisons (.boundary ⟨3, by decide⟩)
    let image := comparison secondComparisons (.boundary ⟨3, by decide⟩)
    image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Turn.Direction.carry positive phase.traversal.terminal.direction source.traversal.initial.direction -
        Turn.Direction.carry positive phase.traversal.initial.direction source.traversal.terminal.direction ∧
      (path second.originalPaths (.boundary ⟨3, by decide⟩)).doubledWinding = phaseEdge.doubledWinding -
        (path first.originalPaths (.boundary ⟨3, by decide⟩)).doubledWinding -
        (Sign.Jump.signJump 1
          ((path second.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval image.interval.lower *
            (phaseEdge.imagPart.eval image.interval.lower *
              (path first.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval
                source.interval.upper)) : Int) +
        Sign.Jump.signJump 1
          ((path second.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval image.interval.upper *
            (phaseEdge.imagPart.eval image.interval.upper *
              (path first.originalPaths (.boundary ⟨3, by decide⟩)).imagPart.eval
                source.interval.lower)) := by
  intro sourceForms targetForms sourceChanges targetChanges sourceAxes targetAxes sourceFrames targetFrames
    maps isometries factorsOriginal sourceVectors imageVectors incidenceFactor mapped
    phaseClearings sourceClearings imageClearings phasePositive sourcePositive imagePositive
    phaseReading sourceFrameValues imageFrameValues
  let source := comparison firstComparisons (.boundary ⟨3, by decide⟩)
  let image := comparison secondComparisons (.boundary ⟨3, by decide⟩)
  have firstUnit := first.law.2.1 (.boundary ⟨3, by decide⟩)
  have secondUnit := second.law.2.1 (.boundary ⟨3, by decide⟩)
  have sourceInitial : source.interval.lower = 0 := source.start_eq.trans firstUnit.1
  have sourceTerminal : source.interval.upper = 1 := source.stop_eq.trans firstUnit.2
  have imageInitial : image.interval.lower = 0 := image.start_eq.trans secondUnit.1
  have imageTerminal : image.interval.upper = 1 := image.stop_eq.trans secondUnit.2
  have proper : image.interval.lower < image.interval.upper := by
    rewrite [imageInitial, imageTerminal]
    decide
  have initial : 1 - image.interval.lower = source.interval.upper := by
    rewrite [imageInitial, sourceTerminal]
    decide
  have terminal : 1 - image.interval.upper = source.interval.lower := by
    rewrite [imageTerminal, sourceInitial]
    decide
  let unit : ∀ time, image.interval.Contains time → (0 : Rational) ≤ time ∧ time ≤ 1 :=
    fun time inside => ⟨imageInitial.symm.trans_le inside.1, inside.2.trans_eq imageTerminal⟩
  have sourceReading (time : Rational) (inside : image.interval.Contains time) :
      Path.value (path first.originalPaths (.boundary ⟨3, by decide⟩)) parameter (1 - time) =
        Pair.scale (sourceClearings time)
          ⟨(Point.Vector.transform (sourceFrames time (unit time inside)).map.matrix
            (sourceVectors (1 - time))).x,
            (Point.Vector.transform (sourceFrames time (unit time inside)).map.matrix
              (sourceVectors (1 - time))).y⟩ := by
    have actual := physical_value firstOriginal first firstCanonical firstTerminal (1 - time)
    have frame := sourceFrameValues time (unit time inside)
    apply Pair.ext
    · exact (congrArg (fun value : Pair Rational 1 => value.re) actual).trans (congrArg Point.x frame)
    · exact (congrArg (fun value : Pair Rational 1 => value.im) actual).trans (congrArg Point.y frame)
  have imageReading (time : Rational) (inside : image.interval.Contains time) :
      Path.value (path second.originalPaths (.boundary ⟨3, by decide⟩)) parameter time =
        Pair.scale (imageClearings time)
          ⟨(Point.Vector.transform (targetFrames time (unit time inside)).map.matrix (imageVectors time)).x,
            (Point.Vector.transform (targetFrames time (unit time inside)).map.matrix (imageVectors time)).y⟩ := by
    have actual := physical_value secondOriginal second secondCanonical secondTerminal time
    have frame := imageFrameValues time (unit time inside)
    apply Pair.ext
    · exact (congrArg (fun value : Pair Rational 1 => value.re) actual).trans (congrArg Point.x frame)
    · exact (congrArg (fun value : Pair Rational 1 => value.im) actual).trans (congrArg Point.y frame)
  exact Winding.Comparison.reflected_frame_readings phase source image phaseInterval proper 1 initial terminal
    (fun time inside => sourceForms time (unit time inside))
    (fun time inside => targetForms time (unit time inside))
    (fun time inside => sourceChanges time (unit time inside))
    (fun time inside => targetChanges time (unit time inside)) sourceAxes targetAxes
    (fun time inside => sourceFrames time (unit time inside))
    (fun time inside => targetFrames time (unit time inside))
    (fun time inside => maps time (unit time inside))
    (fun time inside => isometries time (unit time inside))
    (fun time inside => factorsOriginal time (unit time inside)) sourceVectors imageVectors incidenceFactor
    (fun time inside => mapped time (unit time inside)) phaseClearings sourceClearings imageClearings
    (fun time inside => phasePositive time (unit time inside))
    (fun time inside => sourcePositive time (unit time inside))
    (fun time inside => imagePositive time (unit time inside))
    (fun time inside => phaseReading time (unit time inside)) sourceReading imageReading

/-- Frame transitions sew original physical occurrences with their scanned phase and both connector inventories.

Each internal pair retains its three original comparisons and its genuine
metric, frame, map and tangent witnesses. The occurrence permutation and
same-leaf fillings derive the global sums without cancelling a nonzero
phase; every local endpoint-carry, crossing and raw correction survives.
-/
theorem connector_inventory_of_frames
    {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} (checked : Incidence gluing)
    (boxes : Slot owner → Box) (coordinates : Slot owner → VectorData (Sparse Rational 2) 2)
    (floors : Slot owner → Rational) (matrices : Slot owner → Rational → Matrix2 Rational)
    (vectors : Slot owner → Point Rational)
    (retained : ∀ slot, LeafData (coordinates slot 0) (coordinates slot 1) (boxes slot) (floors slot))
    (realized : ∀ slot, Realization (matrices slot) (vectors slot) (coordinates slot))
    (canonical : ∀ slot, (retained slot).vertices = vertices (boxes slot))
    (initial : ∀ slot, (boxes slot).xLower = 0) (terminal : ∀ slot, (boxes slot).xUpper = 1)
    {parameter : Rational} (positive : 0 < parameter)
    (supplied : ∀ slot, Comparisons (retained slot).originalPaths parameter)
    (phaseEdges : Fin owner.internalEdges.length → PolynomialEdge)
    (phases : ∀ index, Winding.Comparison (phaseEdges index) parameter)
    (phaseIntervals : ∀ index, (phases index).interval =
      (comparison (supplied (.interior index true)) (.boundary ⟨3, by decide⟩)).interval)
    (sourceForms targetForms : Fin owner.internalEdges.length →
      ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Gram Rational)
    (sourceChanges : ∀ index time inside,
      Pair.ParameterMap Rational (sourceForms index time inside).determinant parameter)
    (targetChanges : ∀ index time inside,
      Pair.ParameterMap Rational (targetForms index time inside).determinant parameter)
    (sourceAxes targetAxes : Fin owner.internalEdges.length → Rational → Point Rational)
    (sourceFrames : ∀ index time inside,
      Gram.Frame (sourceForms index time inside) (sourceChanges index time inside) (sourceAxes index time))
    (targetFrames : ∀ index time inside,
      Gram.Frame (targetForms index time inside) (targetChanges index time inside) (targetAxes index time))
    (maps : Fin owner.internalEdges.length → ∀ time, (0 : Rational) ≤ time ∧ time ≤ 1 → Matrix2.Invertible Rational)
    (isometries : ∀ index time inside,
      Gram.Isometry (sourceForms index time inside) (targetForms index time inside) (maps index time inside))
    (factorsOriginal : ∀ index time inside, (sourceChanges index time inside).factor =
      (targetChanges index time inside).factor * (isometries index time inside).factor)
    (sourceVectors imageVectors : Fin owner.internalEdges.length → Rational → Point Rational)
    (incidenceFactor : Fin owner.internalEdges.length → Rational → Rational)
    (mapped : ∀ index time inside, imageVectors index time = Point.Vector.scale (incidenceFactor index time)
      (Point.Vector.transform (maps index time inside).matrix (sourceVectors index (1 - time))))
    (phaseClearings sourceClearings imageClearings : Fin owner.internalEdges.length → Rational → Rational)
    (phasePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < phaseClearings index time)
    (sourcePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < sourceClearings index time)
    (imagePositive : ∀ index time, (0 : Rational) ≤ time ∧ time ≤ 1 → 0 < imageClearings index time)
    (phaseReading : ∀ index time inside, Path.value (phaseEdges index) parameter time =
      Pair.scale (phaseClearings index time) (Pair.scale (incidenceFactor index time)
        (Pair.scale (sourceFrames index time inside).quadrance⁻¹
          ⟨(Point.Vector.transform (targetFrames index time inside).map.matrix
            (Point.Vector.transform (maps index time inside).matrix (sourceAxes index time))).x,
            (Point.Vector.transform (targetFrames index time inside).map.matrix
              (Point.Vector.transform (maps index time inside).matrix (sourceAxes index time))).y⟩)))
    (sourceFrameValues : ∀ index time inside,
      Point.Vector.transform
        (matrices (.interior index false) ((boxes (.interior index false)).yLower +
          (1 - time) * ((boxes (.interior index false)).yUpper - (boxes (.interior index false)).yLower)))
        (vectors (.interior index false)) = Point.Vector.scale (sourceClearings index time)
          (Point.Vector.transform (sourceFrames index time inside).map.matrix (sourceVectors index (1 - time))))
    (imageFrameValues : ∀ index time inside,
      Point.Vector.transform
        (matrices (.interior index true) ((boxes (.interior index true)).yLower +
          time * ((boxes (.interior index true)).yUpper - (boxes (.interior index true)).yLower)))
        (vectors (.interior index true)) = Point.Vector.scale (imageClearings index time)
          (Point.Vector.transform (targetFrames index time inside).map.matrix (imageVectors index time))) :
    (∀ index : Fin owner.internalEdges.length,
      let sourceEdge := path (retained (.interior index false)).originalPaths (.boundary ⟨3, by decide⟩)
      let imageEdge := path (retained (.interior index true)).originalPaths (.boundary ⟨3, by decide⟩)
      let source := comparison (supplied (.interior index false)) (.boundary ⟨3, by decide⟩)
      let image := comparison (supplied (.interior index true)) (.boundary ⟨3, by decide⟩)
      let phase := phases index
      image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
        image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
          Turn.Direction.carry positive phase.traversal.terminal.direction source.traversal.initial.direction -
          Turn.Direction.carry positive phase.traversal.initial.direction source.traversal.terminal.direction ∧
        imageEdge.doubledWinding = (phaseEdges index).doubledWinding - sourceEdge.doubledWinding -
          (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
            ((phaseEdges index).imagPart.eval image.interval.lower *
              sourceEdge.imagPart.eval source.interval.upper)) : Int) +
          Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
            ((phaseEdges index).imagPart.eval image.interval.upper *
              sourceEdge.imagPart.eval source.interval.lower))) ∧
    let first := fun slot : Slot owner =>
      (comparison (supplied slot) (.boundary ⟨2, by decide⟩)).traversal.turn
    let last := fun slot : Slot owner =>
      (comparison (supplied slot) (.boundary ⟨0, by decide⟩)).traversal.turn
    let physical := fun slot : Slot owner =>
      (comparison (supplied slot) (.boundary ⟨3, by decide⟩)).traversal.turn
    let phaseFold := Lifted.sum positive (fun index => (phases index).traversal.turn)
      (List.ofFn (fun index : Fin owner.internalEdges.length => index))
    Lifted.sum positive physical checked.faceOccurrences =
      Lifted.compose (Lifted.sum positive physical (Slot.boundaryOccurrences owner)) phaseFold ∧
      Lifted.compose (Lifted.sum positive first checked.faceOccurrences)
        (Lifted.compose (Lifted.sum positive physical (Slot.boundaryOccurrences owner)) phaseFold) =
          (Lifted.sum positive last checked.faceOccurrences).inverse := by
  have each (index : Fin owner.internalEdges.length) := physical_readings_of_frames
    (realized (.interior index false)) (realized (.interior index true))
    (retained (.interior index false)) (retained (.interior index true))
    (canonical (.interior index false)) (canonical (.interior index true))
    (terminal (.interior index false)) (terminal (.interior index true)) positive
    (supplied (.interior index false)) (supplied (.interior index true)) (phases index) (phaseIntervals index)
    (sourceForms index) (targetForms index) (sourceChanges index) (targetChanges index)
    (sourceAxes index) (targetAxes index) (sourceFrames index) (targetFrames index)
    (maps index) (isometries index) (factorsOriginal index) (sourceVectors index) (imageVectors index)
    (incidenceFactor index) (mapped index) (phaseClearings index) (sourceClearings index) (imageClearings index)
    (phasePositive index) (sourcePositive index) (imagePositive index) (phaseReading index)
    (sourceFrameValues index) (imageFrameValues index)
  refine ⟨each, ?_⟩
  dsimp only
  let first := fun slot : Slot owner =>
    (comparison (supplied slot) (.boundary ⟨2, by decide⟩)).traversal.turn
  let last := fun slot : Slot owner =>
    (comparison (supplied slot) (.boundary ⟨0, by decide⟩)).traversal.turn
  let physical := fun slot : Slot owner =>
    (comparison (supplied slot) (.boundary ⟨3, by decide⟩)).traversal.turn
  let indices := List.ofFn (fun index : Fin owner.internalEdges.length => index)
  let pairing := fun index : Fin owner.internalEdges.length =>
    ((.interior index false : Slot owner), (.interior index true : Slot owner))
  let pairValue := fun pair : Slot owner × Slot owner => Lifted.compose (physical pair.1) (physical pair.2)
  have pairReading (index : Fin owner.internalEdges.length) :
      pairValue (pairing index) = (phases index).traversal.turn := by
    change Lifted.compose (physical (.interior index false)) (physical (.interior index true)) = _
    have target : physical (.interior index true) =
        Lifted.compose (phases index).traversal.turn (physical (.interior index false)).inverse := (each index).1
    rewrite [target]
    exact (Lifted.compose_assoc _ _ _).symm.trans
      ((congrArg (fun turn => Lifted.compose turn (physical (.interior index false)).inverse)
        (Lifted.compose_comm (physical (.interior index false)) (phases index).traversal.turn)).trans
          ((Lifted.compose_assoc _ _ _).trans
            ((congrArg (Lifted.compose (phases index).traversal.turn)
              (Lifted.compose_inverse (physical (.interior index false)))).trans
                (Lifted.compose_zero positive (phases index).traversal.turn))))
  have order : indices.map pairing = Slot.internalPairs owner := OfFn.Basic.map_ofFn
  have paired : Lifted.sum positive pairValue (Slot.internalPairs owner) =
      Lifted.sum positive (fun index => (phases index).traversal.turn) indices :=
    (congrArg (Lifted.sum positive pairValue) order).symm.trans
      ((Lifted.sum_map positive pairValue pairing indices).trans
        (Lifted.sum_congr positive indices (fun index => pairValue (pairing index))
          (fun index => (phases index).traversal.turn) (fun index _member => pairReading index)))
  have sewn := (Lifted.sum_sewn positive physical checked.faceOccurrences (Slot.boundaryOccurrences owner)
    (Slot.internalPairs owner) checked.occurrence_permutation).trans
      (congrArg (Lifted.compose (Lifted.sum positive physical (Slot.boundaryOccurrences owner))) paired)
  have localInventory := Lifted.sum_congr positive checked.faceOccurrences
    (fun slot => Lifted.compose (first slot) (physical slot)) (fun slot => (last slot).inverse)
    (fun slot _member => (connector_readings_of_comparisons (realized slot) (retained slot)
      (canonical slot) (initial slot) positive (supplied slot)).1)
  have all := (Lifted.sum_compose positive first physical checked.faceOccurrences).symm.trans
    (localInventory.trans (Lifted.inverse_sum positive last checked.faceOccurrences).symm)
  exact ⟨sewn, (congrArg (Lifted.compose (Lifted.sum positive first checked.faceOccurrences)) sewn).symm.trans all⟩

end FramePairing

end Strip

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
