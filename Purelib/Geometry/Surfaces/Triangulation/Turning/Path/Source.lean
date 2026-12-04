module

import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Data.List.Permutation
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
public import Purelib.RationalFunctions.Curve.Turning.Frame
import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Tactic.QuotientFreeOmega

/-!
# Admitted sources on an actual closed triangle coframe word

Original triangle rays and positive pointwise coframes determine the same
six chronological image scans, including their open endpoint carries.
Retained source, chord and cell observations then derive genuine analytic
readings; actual image incidence pays the endpoint telescope in the same
canonical period. No prescribed winding or source-period identity enters
the construction.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Chain
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Riemann.Periods
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)

/-- A genuine unit-interval point keeps both original rational endpoint bounds. -/
abbrev UnitTime := {time : Rational // 0 ≤ time ∧ time ≤ 1}

/-- The actual side slots of the original alternating word are zero, two and four. -/
@[expose] def side (position : Fin 3) : Fin 6 :=
  Fin.cases 0 (fun rest => Fin.cases 2 (fun _ => 4) rest) position

/-- Exterior slots belong to their genuine following vertex, in vertex order one, two and zero. -/
@[expose] def exterior (position : Fin 3) : Fin 6 :=
  Fin.cases 5 (fun rest => Fin.cases 1 (fun _ => 3) rest) position

section

variable {parameter : Rational} (positive : 0 < parameter)
  {form : Gram Rational} {a b c axis : Point Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter}
  (formPositive : form.Positive) (triangle : Dissection form a b c)
  (referenceFrame : Gram.Frame form change axis) (changePositive : 0 < change.factor)
  (curves : Fin 6 → RationalCurve) (rays : ∀ index, Prepared (curves index) 0 1)
  (raw : ∀ index, Comparison (rays index).edge parameter)
  (sideFactor : Fin 3 → Rational → Rational) (exteriorFactor : Fin 3 → Rational)
  (sidePositive : ∀ position time, (raw (side position)).interval.Contains time → 0 < sideFactor position time)
  (exteriorPositive : ∀ position, 0 < exteriorFactor position)
  (sideValue : ∀ position time, Path.value (rays (side position)).edge parameter time =
    let vector := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
    Pair.scale (sideFactor position time) ⟨vector.x, vector.y⟩)
  (exteriorValue : ∀ position time, Path.value (rays (exterior position)).edge parameter time =
    let first := transform referenceFrame.map.matrix (opposite (triangle.rightVectorAt position))
    let last := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
    Pair.scale (exteriorFactor position)
      ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
  (rawPath : PathBoundary.PathEndpoints (fun index => (raw index).traversal.initial.direction)
    (fun index => (raw index).traversal.terminal.direction) JacobianTriangle.word
    (raw 0).traversal.initial.direction (raw 0).traversal.initial.direction)
  (matrices : Fin 6 → Matrix (RationalFunction 2))
  (images : ∀ index, (rays index).MatrixImage (matrices index))
  (targets : ∀ index, Prepared (images index).2.1.curve 0 1)
  (scans : ∀ index, Comparison (targets index).edge parameter)
  (bases : Fin 6 → RationalMap) (coframe : Point Rational → Matrix Rational)
  (sourceDefined : ∀ index (time : UnitTime), (curves index).denominatorAt time.val ≠ 0)
  (baseDefined : ∀ index (time : UnitTime), (bases index).Defined (⟨time.val, 0⟩ : Point Rational))
  (matrixDefined : ∀ index (time : UnitTime), Matrix.RationalFunctions.Defined (matrices index)
    (Point.environment (⟨time.val, 0⟩ : Point Rational)))
  (matrixReading : ∀ index (time : UnitTime), Matrix.RationalFunctions.eval
    (Point.environment (⟨time.val, 0⟩ : Point Rational)) (matrices index) =
      coframe ((bases index).eval (⟨time.val, 0⟩ : Point Rational)))
  (forms : Fin 6 → UnitTime → Gram Rational)
  (changes : ∀ index time, Pair.ParameterMap Rational (forms index time).determinant parameter)
  (frames : ∀ index time, Gram.Frame (forms index time) (changes index time) (⟨1, 0⟩ : Point Rational))
  (frameReading : ∀ index time,
    coframe ((bases index).eval (⟨time.val, 0⟩ : Point Rational)) = (frames index time).map.matrix)
  (first mixed last : Fin 6 → Rational → Rational)
  (coefficients : ∀ index time, (forms index time).matrix.a = first index time.val ∧
    (forms index time).matrix.b = mixed index time.val ∧ (changes index time).factor = last index time.val)
  (lowerA lowerD ceiling : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
  (ceilingNonnegative : 0 ≤ ceiling)
  (bounds : ∀ index (time : UnitTime), lowerA ≤ first index time.val ∧ lowerD ≤ last index time.val ∧
    mixed index time.val ^ 2 ≤ ceiling)
  (baseMeetings : ∀ index, (bases index).eval (⟨1, 0⟩ : Point Rational) =
    (bases (JacobianTriangle.successor index)).eval (⟨0, 0⟩ : Point Rational))
  (rayFactors : Fin 6 → Rational) (rayPositive : ∀ index, 0 < rayFactors index)
  (rayMeetings : ∀ index, (rays (JacobianTriangle.successor index)).chartPoint 0 =
    ⟨rayFactors index * ((rays index).chartPoint 1).x, rayFactors index * ((rays index).chartPoint 1).y⟩)

/-- Original unit preparations fix both retained scanner endpoint parameters. -/
private theorem raw_bounds (index : Fin 6) : (raw index).interval.lower = 0 ∧ (raw index).interval.upper = 1 :=
  ⟨(raw index).start_eq.trans (rays index).edge_start, (raw index).stop_eq.trans (rays index).edge_stop⟩

/-- Original image preparations fix both independent target scanner endpoints. -/
private theorem target_bounds (index : Fin 6) :
    (scans index).interval.lower = 0 ∧ (scans index).interval.upper = 1 :=
  ⟨(scans index).start_eq.trans (targets index).edge_start, (scans index).stop_eq.trans (targets index).edge_stop⟩

/-- A retained raw scan point has its genuine original unit-domain witness. -/
private def unitTime (index : Fin 6) (time : Rational) (inside : (raw index).interval.Contains time) : UnitTime :=
  ⟨time, Eq.mp (congrArg₂ (fun first last : Rational => first ≤ time ∧ time ≤ last)
    (raw_bounds curves rays raw index).1 (raw_bounds curves rays raw index).2) inside⟩

include sourceDefined matrixDefined matrixReading frameReading coefficients positiveA positiveD
  ceilingNonnegative bounds

/-- Actual retained matrix-image points and canonical frame data derive every open crossing, raw and carry reading. -/
private theorem paired_readings (index : Fin 6) :
    (scans index).traversal.crossings = (raw index).traversal.crossings ∧
      (targets index).edge.doubledWinding = (rays index).edge.doubledWinding ∧
      (scans index).traversal.turn.winding - (raw index).traversal.turn.winding =
        Direction.branchCarry (raw index).traversal.initial.direction (raw index).traversal.terminal.direction -
          Direction.branchCarry (scans index).traversal.initial.direction
          (scans index).traversal.terminal.direction := by
  have same : (scans index).interval = (raw index).interval := by
    apply (Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨(target_bounds curves rays matrices images targets scans index).1.trans
      (raw_bounds curves rays raw index).1.symm,
      (target_bounds curves rays matrices images targets scans index).2.trans
        (raw_bounds curves rays raw index).2.symm⟩
  have proper : (raw index).interval.lower < (raw index).interval.upper := by
    rewrite [(raw_bounds curves rays raw index).1, (raw_bounds curves rays raw index).2]
    decide
  have reading (time : Rational) (inside : (raw index).interval.Contains time) :
      (targets index).position parameter time =
        (let vector := transform (frames index (unitTime curves rays raw index time inside)).map.matrix
          ((rays index).chartPoint time); (⟨vector.x, vector.y⟩ : Pair Rational parameter)) := by
    let held := unitTime curves rays raw index time inside
    have actual := (images index).point time (sourceDefined index held) (matrixDefined index held)
    have matrix := (matrixReading index held).trans (frameReading index held)
    have value := actual.trans (congrArg (fun value => transform value ((rays index).chartPoint time)) matrix)
    exact Pair.ext (congrArg Point.x value) (congrArg Point.y value)
  have actual := (targets index).positive_frame_readings (raw index) (scans index) same proper
    (fun time inside => forms index (unitTime curves rays raw index time inside))
    (fun time inside => changes index (unitTime curves rays raw index time inside))
    (fun time inside => frames index (unitTime curves rays raw index time inside))
    (first index) (mixed index) (last index)
    (fun time inside => coefficients index (unitTime curves rays raw index time inside))
    (rays index).chartPoint (fun time => ((curves index).denominatorAt time).normSq) (fun _ => 1)
    lowerA lowerD ceiling positiveA positiveD ceilingNonnegative
    (fun time inside => bounds index (unitTime curves rays raw index time inside))
    (fun time inside => (rays index).scale_positive time
      (sourceDefined index (unitTime curves rays raw index time inside)))
    (fun _ _ => by decide)
    (fun time inside => (rays index).value_eq parameter time
      (sourceDefined index (unitTime curves rays raw index time inside)))
    (fun time inside => (reading time inside).trans (Pair.scale_one _).symm)
    (fun time inside => (images index).defined time
      (sourceDefined index (unitTime curves rays raw index time inside))
      (matrixDefined index (unitTime curves rays raw index time inside)))
  exact ⟨actual.1, actual.2.1, actual.2.2.1⟩

omit frameReading coefficients positiveA positiveD ceilingNonnegative bounds
include baseDefined baseMeetings rayPositive rayMeetings

/-- Actual original base and ray meetings derive every adjacent image direction, including the final closing seam. -/
private theorem image_meeting (index : Fin 6) : (scans index).traversal.terminal.direction =
    (scans (JacobianTriangle.successor index)).traversal.initial.direction := by
  let next := JacobianTriangle.successor index
  have before := target_bounds curves rays matrices images targets scans index
  have after := target_bounds curves rays matrices images targets scans next
  let firstTime : UnitTime := ⟨(scans index).interval.upper, by rewrite [before.2]; exact ⟨by decide, by decide⟩⟩
  let lastTime : UnitTime := ⟨(scans next).interval.lower, by rewrite [after.1]; exact ⟨by decide, by decide⟩⟩
  have base : (bases index).eval (⟨firstTime.val, 0⟩ : Point Rational) =
      (bases next).eval (⟨lastTime.val, 0⟩ : Point Rational) := by
    change (bases index).eval (⟨(scans index).interval.upper, 0⟩ : Point Rational) =
      (bases next).eval (⟨(scans next).interval.lower, 0⟩ : Point Rational)
    rewrite [before.2, after.1]
    exact baseMeetings index
  have ray : (rays next).chartPoint lastTime.val =
      ⟨rayFactors index * ((rays index).chartPoint firstTime.val).x,
        rayFactors index * ((rays index).chartPoint firstTime.val).y⟩ := by
    change (rays next).chartPoint (scans next).interval.lower =
      ⟨rayFactors index * ((rays index).chartPoint (scans index).interval.upper).x,
        rayFactors index * ((rays index).chartPoint (scans index).interval.upper).y⟩
    rewrite [after.1, before.2]
    exact rayMeetings index
  exact ((images index).sample_direction_eq_of_base_ray (rays index) (rays next)
    (lastImage := images next) (bases index) (bases next) coframe firstTime.val lastTime.val
    (sourceDefined index firstTime) (sourceDefined next lastTime)
    (baseDefined index firstTime) (baseDefined next lastTime)
    (matrixDefined index firstTime) (matrixDefined next lastTime)
    (fun _ => matrixReading index firstTime) (fun _ => matrixReading next lastTime) base (rayFactors index) ray
    (targets index) (targets next) (scans index).traversal.terminal (scans next).traversal.initial
    (rayPositive index)).symm

/-- The same supplied six coframe images form their genuine closed chronological sample path. -/
theorem image_path : PathBoundary.PathEndpoints
    (fun index => (scans index).traversal.initial.direction)
    (fun index => (scans index).traversal.terminal.direction) JacobianTriangle.word
    (scans 0).traversal.initial.direction (scans 0).traversal.initial.direction := by
  have joined (index : Fin 6) := image_meeting curves rays matrices images targets scans bases coframe
    sourceDefined baseDefined matrixDefined matrixReading baseMeetings rayFactors rayPositive rayMeetings index
  have adjacent (index : Fin 5) : (scans index.castSucc).traversal.terminal.direction =
      (scans index.succ).traversal.initial.direction := by
    have next : JacobianTriangle.successor index.castSucc = index.succ :=
      (by decide : ∀ index : Fin 5, JacobianTriangle.successor index.castSucc = index.succ) index
    exact (joined index.castSucc).trans
      (congrArg (fun entry => (scans entry).traversal.initial.direction) next)
  have actual := PathBoundary.pathEndpoints_ofFn
    (fun index => (scans index).traversal.initial.direction)
    (fun index => (scans index).traversal.terminal.direction) (fun index : Fin 6 => index) adjacent
  exact actual.castFinish (joined 5)

include formPositive triangle referenceFrame changePositive sidePositive exteriorPositive
  sideValue exteriorValue rawPath
  frameReading coefficients positiveA positiveD ceilingNonnegative bounds

/-- Genuine original triangle rays calibrate the closed coframe word in its same positive parameter.

Independent raw and image scans retain all endpoint phases and open carry
corrections. The original dissection proves the raw full turn; actual
matrix/base/ray incidence closes the image word before its count and full
lift are identified. No period, source, Euler or charge result is assumed.
-/
theorem image_readings :
    (∀ index, (scans index).traversal.turn.winding - (raw index).traversal.turn.winding =
      Direction.branchCarry (raw index).traversal.initial.direction (raw index).traversal.terminal.direction -
        Direction.branchCarry (scans index).traversal.initial.direction (scans index).traversal.terminal.direction) ∧
    Lifted.sum positive (fun index => (scans index).traversal.turn) JacobianTriangle.word = Lifted.fullTurn positive ∧
    (JacobianTriangle.word.map (fun index => (scans index).traversal.crossings)).foldl Int.add 0 = 1 ∧
    (JacobianTriangle.word.map (fun index => (targets index).edge.doubledWinding)).foldl Int.add 0 = 4 := by
  have paired (index : Fin 6) := paired_readings curves rays raw matrices images targets scans bases coframe
    sourceDefined matrixDefined matrixReading forms changes frames frameReading first mixed last coefficients
    lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds index
  have closed := image_path curves rays matrices images targets scans bases coframe sourceDefined baseDefined
    matrixDefined matrixReading baseMeetings rayFactors rayPositive rayMeetings
  have original := triangle.reference_scan_sum_of_parameter formPositive positive referenceFrame changePositive
    raw side exterior (fun index => ⟨(rays index).edge_start, (rays index).edge_stop⟩)
    sideFactor exteriorFactor sidePositive exteriorPositive sideValue exteriorValue
  change Lifted.sum positive (fun index => (raw index).traversal.turn) JacobianTriangle.word = _ at original
  have source := Comparison.sum_initial_compose_turn raw positive JacobianTriangle.word rawPath
  have sourceTurns := Lifted.compose_left_cancel _ _ _ source
  have sourceCount : (JacobianTriangle.word.map (fun index => (raw index).traversal.crossings)).foldl Int.add 0 = 1 :=
    congrArg Lifted.winding (sourceTurns.symm.trans original)
  have count : (JacobianTriangle.word.map (fun index => (scans index).traversal.crossings)).foldl Int.add 0 = 1 := by
    change ((((((0 + (scans 0).traversal.crossings) + (scans 1).traversal.crossings) +
      (scans 2).traversal.crossings) + (scans 3).traversal.crossings) + (scans 4).traversal.crossings) +
        (scans 5).traversal.crossings) = 1
    rewrite [(paired 0).1, (paired 1).1, (paired 2).1, (paired 3).1, (paired 4).1, (paired 5).1]
    exact sourceCount
  have target := Comparison.sum_initial_compose_turn scans positive JacobianTriangle.word closed
  have targetTurns := Lifted.compose_left_cancel _ _ _ target
  have full : Lifted.sum positive (fun index => (scans index).traversal.turn) JacobianTriangle.word =
      Lifted.fullTurn positive := by
    rewrite [count] at targetTurns
    exact targetTurns
  have rawCount := Comparison.closed_sum_raw scans JacobianTriangle.word closed
  exact ⟨fun index => (paired index).2.2, full, count, rawCount.trans (congrArg (fun value : Int => 4 * value) count)⟩

section AdmittedSources

variable
  {intervals : Fin 6 → Interval.Bounds}
  {covers : ∀ index, Path.Cover (targets index).edge (intervals index)}
  {leaves : ∀ index, List (Path.Cover.Leaf (targets index).edge)}
  {physical : ∀ index, Fin (leaves index).length → Partition.Interval}
  {rawExpressions : Fin 6 → RationalPolynomial}
  {floors uppers numeratorFactors : Fin 6 → Rational}
  (banks : ∀ index, CoverSources (targets index) (intervals index) (covers index) (leaves index)
    (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index))
  (chords : ∀ index, Chords (banks index) parameter)
  (coverScans : ∀ index, Comparison (targets index).edge parameter)
  (coverIntervals : ∀ index, (coverScans index).interval = intervals index)
  (coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (targets index).edge span)
    (coverScans index).traversal.cover (coverIntervals index))
  (rootPartials : Fin 6 → VectorData CoordinatePolynomial 2)
  (rootPartialsOriginal : ∀ index, rootPartials index = (targets index).edge.derivatives)
  (rawOriginal : ∀ index, rawExpressions index = (targets index).turningExpression (rootPartials index) parameter)
  (programs : Fin 6 → RefinementProgram)
  (admitted : ∀ index, (programs index).Admits ((targets index).turningCoefficient parameter))
  (observations : ∀ index, (programs index).Observation)
  (leafObservations : ∀ index leaf, ((banks index).sources.get leaf).program.Observation)
  (chordPrograms : ∀ index, Fin (leaves index).length → RefinementProgram)
  (chordAdmitted : ∀ index leaf, (chordPrograms index leaf).Admits
    (((chords index).preparations.get leaf).turningCoefficient parameter))
  (chordObservations : ∀ index leaf, (chordPrograms index leaf).Observation)
  (partials : ∀ index, Fin (leaves index).length → Fin 2 → VectorData CoordinatePolynomial 2)
  (partialsOriginal : ∀ index leaf side,
    partials index leaf side = ((chords index).pairedPreparations leaf side).edge.derivatives)
  (pivots transverses pivotDerivatives transverseDerivatives :
    ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial)
  (pivotsOriginal : ∀ index leaf side, pivots index leaf side = if ((chords index).cell leaf).axis then
    ((chords index).pairedPreparations leaf side).edge.imagPart else
      ((chords index).pairedPreparations leaf side).edge.realPart)
  (transversesOriginal : ∀ index leaf side, transverses index leaf side = if ((chords index).cell leaf).axis then
    DensePolynomial.scale (-1 / parameter) ((chords index).pairedPreparations leaf side).edge.realPart else
      ((chords index).pairedPreparations leaf side).edge.imagPart)
  (pivotDerivativesOriginal : ∀ index leaf side,
    pivotDerivatives index leaf side = Dense.Derivative.derivative (pivots index leaf side))
  (transverseDerivativesOriginal : ∀ index leaf side,
    transverseDerivatives index leaf side = Dense.Derivative.derivative (transverses index leaf side))
  (values : ∀ index leaf side, Quotient.Values (transverses index leaf side) (pivots index leaf side)
    (transverseDerivatives index leaf side) (pivotDerivatives index leaf side)
      ((chords index).pairedIntervals leaf side))
  (radii factors : ∀ index, Fin (leaves index).length → Rational)
  (radiiOriginal : ∀ index leaf, radii index leaf = (values index leaf 0).numeratorBounds.value /
    ((chords index).cell leaf).pivotCertificate.squaredFloor + 1)
  (factorsOriginal : ∀ index leaf, factors index leaf = 1 / (2 * radii index leaf))
  (common : ∀ index, Fin (leaves index).length → RefinementProgram)
  (commonAdmitted : ∀ index leaf, (common index leaf).Admits (fun time =>
    (⟨2 * radii index leaf / (1 + parameter * (-radii index leaf + 2 * radii index leaf * time) ^ 2), 0⟩ : Canonical)))
  (positions : ∀ index, List (Fin (leaves index).length))
  (positionsOriginal : ∀ index, positions index = (chords index).positions)
  (leafFolds : ∀ index, Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
    (fun leaf => (leafObservations index leaf).geometric) (positions index))
  (chordFolds : ∀ index, Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
    (fun leaf => (chordObservations index leaf).geometric) (positions index))
  (reciprocal : Rational) (reciprocalOriginal : reciprocal = (1 - 0 : Rational)⁻¹)
  (normalized : Fin 6 → List Partition.Interval)
  (occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length)
  (inventory : ∀ index, positions index = List.ofFn (occurrences index))
  (normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
    (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨0, 1⟩ reciprocal reciprocalOriginal
      (physical index (occurrences index leaf)))
  (leafWords : Fin 6 → List RefinementProgram)
  (leafWordsOriginal : ∀ index,
    leafWords index = (positions index).map (fun leaf => ((banks index).sources.get leaf).program))
  (parts : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    AxisPartition 0 1 (cuts ((chords index).first leaf) ((chords index).last leaf)))
  (radial : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    CellPrograms ((chords index).curves leaf) ((chords index).first leaf) ((chords index).last leaf)
      parameter ((parts index).get leaf))
  (tables : ∀ index, CellPrograms.Tables (radial index))
  (cellPrograms : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
    VectorData RefinementProgram ((parts index).get leaf).count)
  (cellProgramsOriginal : ∀ index leaf,
    (cellPrograms index).get leaf = (CellPrograms.Tables.programs (radial index) (tables index)).get leaf)
  (cellObservations : ∀ index (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)),
      (((cellPrograms index).get cell.1) cell.2).Observation)
  (rowWords : ∀ index, Fin (leaves index).length → List RefinementProgram)
  (rowWordsOriginal : ∀ index leaf, rowWords index leaf = List.ofFn ((cellPrograms index).get leaf))
  (rowFolds : ∀ index leaf, Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
    (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell))
  (cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index)))
  (cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
    (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions)
  (cellFolds : ∀ index, Sum.ObservedFold (fun cell => (cellObservations index cell).output)
    (fun cell => (cellObservations index cell).geometric) (cells index))
  (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
  (periodOriginal : periodProgram = canonical.periodProgram)
  (periodView : CoherentNamed × GeometricApproximation)
  (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
  (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
  (initials : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.initial.direction)
  (terminals : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.terminal.direction)
  (initialCompared : ∀ index, NamedEquivalent (initials index).fold.1.name
    (PeriodMatrix.geometricNamed (initials index).fold.2).name)
  (terminalCompared : ∀ index, NamedEquivalent (terminals index).fold.1.name
    (PeriodMatrix.geometricNamed (terminals index).fold.2).name)
  (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
  (whole : Sum.ObservedFold (fun index => (observations index).output)
    (fun index => (observations index).geometric) JacobianTriangle.word)

include banks chords coverScans coverIntervals coverOriginal rootPartials rootPartialsOriginal rawOriginal
  programs admitted observations leafObservations chordPrograms chordAdmitted chordObservations partials
  partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal transversesOriginal
  pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal factorsOriginal
  common commonAdmitted positions positionsOriginal leafFolds chordFolds reciprocal reciprocalOriginal normalized
  occurrences inventory normalizedOriginal leafWords leafWordsOriginal parts radial tables cellPrograms
  cellProgramsOriginal cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFolds canonical
  periodProgram periodOriginal periodView periodOutput periodGeometric initials terminals initialCompared
  terminalCompared periodCompared whole

/-- The six actual programme observations read their original endpoint anchors at the independently derived count one.

Each genuine source, chord and radial-cell cache derives its own reading.
Actual matrix-image incidence pays adjacent endpoint comparisons before
the original chronological fold telescopes. The oriented reference
triangle and positive coframes determine the count; no local reading or
source-period identity is an input, and every open cut carry is retained.
-/
@[noinline] def admitted_reading :
    Endpoint.Reading whole.1 (initials 0).fold.1 (terminals 5).fold.1 periodView.1 1 := by
  have domain (index : Fin 6) (time : Rational) (inside : (scans index).interval.Contains time) :
      (images index).2.1.curve.denominatorAt time ≠ 0 := by
    have ends := target_bounds curves rays matrices images targets scans index
    let held : UnitTime := ⟨time, by
      change (scans index).interval.lower ≤ time ∧ time ≤ (scans index).interval.upper at inside
      rewrite [ends.1, ends.2] at inside
      exact inside⟩
    exact (images index).defined time (sourceDefined index held) (matrixDefined index held)
  let readings := DependentVector.ofFn fun index : Fin 6 =>
    (chords index).admitted_reading_ofObservations positive (coverScans index) (coverIntervals index)
      (coverOriginal index) (scans index) (domain index)
      (by decide : (0 : Rational) < 1) (rootPartials index) (rootPartialsOriginal index) (rawOriginal index)
      (programs index) (admitted index) (observations index) (leafObservations index)
      (chordPrograms index) (chordAdmitted index) (chordObservations index) (partials index) (partialsOriginal index)
      (pivots index) (transverses index) (pivotDerivatives index) (transverseDerivatives index)
      (pivotsOriginal index) (transversesOriginal index) (pivotDerivativesOriginal index)
      (transverseDerivativesOriginal index) (values index) (radii index) (factors index)
      (radiiOriginal index) (factorsOriginal index) (common index) (commonAdmitted index)
      (positions index) (positionsOriginal index) (leafFolds index) (chordFolds index) reciprocal reciprocalOriginal
      (normalized index) (occurrences index) (inventory index) (normalizedOriginal index)
      (leafWords index) (leafWordsOriginal index) (parts index) (radial index) (tables index)
      (cellPrograms index) (cellProgramsOriginal index) (cellObservations index) (rowWords index)
      (rowWordsOriginal index) (rowFolds index) (cells index) (cellsOriginal index) (cellFolds index)
      canonical periodProgram periodOriginal periodView periodOutput periodGeometric (initials index)
      (terminals index) (initialCompared index) (terminalCompared index) periodCompared
  have joined (left right : Fin 6) (adjacent : left.val + 1 = right.val) :
      NamedEquivalent (terminals left).fold.1.name (initials right).fold.1.name := by
    have next : JacobianTriangle.successor left = right := by
      exact (by decide : ∀ left right : Fin 6, left.val + 1 = right.val →
        JacobianTriangle.successor left = right) left right adjacent
    have phase := (image_meeting curves rays matrices images targets scans bases coframe sourceDefined baseDefined
      matrixDefined matrixReading baseMeetings rayFactors rayPositive rayMeetings left).trans
        (congrArg (fun index => (scans index).traversal.initial.direction) next)
    exact Endpoint.Observation.equivalent_ofComparisons canonical periodProgram periodOriginal periodView
      periodGeometric _ _ phase (terminals left) (initials right) (terminalCompared left) (initialCompared right)
  have retained := Endpoint.Reading.ofFn (fun index => (observations index).output)
    (fun index => (initials index).fold.1) (fun index => (terminals index).fold.1) periodView.1
    (fun index => (scans index).traversal.crossings) 0 5 rfl rfl (fun index => readings.get index) joined
    whole.1 whole.2.2.property.1
  have count := (image_readings positive formPositive triangle referenceFrame changePositive curves rays raw
    sideFactor exteriorFactor sidePositive exteriorPositive sideValue exteriorValue rawPath matrices images
    targets scans bases coframe sourceDefined baseDefined matrixDefined matrixReading forms changes frames
    frameReading first mixed last coefficients lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds
    baseMeetings rayFactors rayPositive rayMeetings).2.2.1
  have actual : ((List.ofFn fun index => (scans index).traversal.crossings).foldr Int.add 0) = 1 := by
    change ((((((0 + (scans 0).traversal.crossings) + (scans 1).traversal.crossings) +
      (scans 2).traversal.crossings) + (scans 3).traversal.crossings) + (scans 4).traversal.crossings) +
        (scans 5).traversal.crossings) = 1 at count
    change (scans 0).traversal.crossings + ((scans 1).traversal.crossings +
      ((scans 2).traversal.crossings + ((scans 3).traversal.crossings +
        ((scans 4).traversal.crossings + ((scans 5).traversal.crossings + 0))))) = 1
    omega0
  exact Eq.mp (congrArg (fun count : Int => Endpoint.Reading whole.1 (initials 0).fold.1
    (terminals 5).fold.1 periodView.1 count) actual) retained

/-- Genuine six-piece angular and exterior source observations give the same retained canonical period.

The original triangle and positive coframe geometry independently derive
one full lift, count one and raw normalization four. The actual admitted
programmes derive their open readings; paid endpoint comparisons close
the same original word before the common anchor cancels. No source-period
comparison, per-entry reading or prescribed winding is a premise.
-/
@[noinline] def admitted_period : NamedEquivalent whole.1.name periodView.1.name := by
  let reading := admitted_reading
    (positive := positive) (formPositive := formPositive) (triangle := triangle)
    (referenceFrame := referenceFrame) (changePositive := changePositive) (curves := curves)
    (rays := rays) (raw := raw) (sideFactor := sideFactor)
    (exteriorFactor := exteriorFactor) (sidePositive := sidePositive) (exteriorPositive := exteriorPositive)
    (sideValue := sideValue) (exteriorValue := exteriorValue) (rawPath := rawPath)
    (matrices := matrices) (images := images) (targets := targets)
    (scans := scans) (bases := bases) (coframe := coframe)
    (sourceDefined := sourceDefined) (baseDefined := baseDefined) (matrixDefined := matrixDefined)
    (matrixReading := matrixReading) (forms := forms) (changes := changes)
    (frames := frames) (frameReading := frameReading) (first := first)
    (mixed := mixed) (last := last) (coefficients := coefficients)
    (lowerA := lowerA) (lowerD := lowerD) (ceiling := ceiling)
    (positiveA := positiveA) (positiveD := positiveD) (ceilingNonnegative := ceilingNonnegative)
    (bounds := bounds) (baseMeetings := baseMeetings) (rayFactors := rayFactors)
    (rayPositive := rayPositive) (rayMeetings := rayMeetings) (banks := banks)
    (chords := chords) (coverScans := coverScans) (coverIntervals := coverIntervals)
    (coverOriginal := coverOriginal) (rootPartials := rootPartials) (rootPartialsOriginal := rootPartialsOriginal)
    (rawOriginal := rawOriginal) (programs := programs) (admitted := admitted)
    (observations := observations) (leafObservations := leafObservations) (chordPrograms := chordPrograms)
    (chordAdmitted := chordAdmitted) (chordObservations := chordObservations) (partials := partials)
    (partialsOriginal := partialsOriginal) (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (pivotsOriginal := pivotsOriginal)
    (transversesOriginal := transversesOriginal) (pivotDerivativesOriginal := pivotDerivativesOriginal)
    (transverseDerivativesOriginal := transverseDerivativesOriginal)
    (values := values) (radii := radii) (factors := factors)
    (radiiOriginal := radiiOriginal) (factorsOriginal := factorsOriginal) (common := common)
    (commonAdmitted := commonAdmitted) (positions := positions) (positionsOriginal := positionsOriginal)
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := reciprocal)
    (reciprocalOriginal := reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial)
    (tables := tables) (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal)
    (cellFolds := cellFolds) (canonical := canonical) (periodProgram := periodProgram)
    (periodOriginal := periodOriginal) (periodView := periodView) (periodOutput := periodOutput)
    (periodGeometric := periodGeometric) (initials := initials) (terminals := terminals)
    (initialCompared := initialCompared) (terminalCompared := terminalCompared) (periodCompared := periodCompared)
    (whole := whole)
  have phase := image_meeting curves rays matrices images targets scans bases coframe sourceDefined baseDefined
    matrixDefined matrixReading baseMeetings rayFactors rayPositive rayMeetings 5
  let closed := Endpoint.Observation.equivalent_ofComparisons canonical periodProgram periodOriginal periodView
    periodGeometric _ _ phase (terminals 5) (initials 0) (terminalCompared 5) (initialCompared 0)
  let retained := Endpoint.Reading.reanchor whole.1 (initials 0).fold.1 (terminals 5).fold.1
    (initials 0).fold.1 (initials 0).fold.1 periodView.1 1 reading (NamedEquivalent.refl _) closed
  change NamedEquivalent whole.1.name (CoherentNamed.add
    (CoherentNamed.add (initials 0).fold.1 (CoherentNamed.neg (initials 0).fold.1))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 : Canonical)) periodView.1)).name at retained
  exact retained.trans ((Congruence.coherentAdd_respects
    (CoherentNamed.add (initials 0).fold.1 (CoherentNamed.neg (initials 0).fold.1))
    (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (1 : Canonical)) periodView.1) periodView.1
    (Neg.coherentAdd_neg_right (initials 0).fold.1)
    (Mul.coherentMul_one_left periodView.1)).trans (Add.coherentAdd_zero_left periodView.1))

section Curvature

open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Field

open Purelib.Geometry.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Data.List

variable {cellCount : Nat}
  {cellMetrics : Fin cellCount → Metric.Field}
  {cellPartials : ∀ cell, Metric.Field.Expressions (cellMetrics cell)}
  {cellConnections : ∀ cell, Metric.Connection.Expressions (cellMetrics cell) (cellPartials cell)}
  {cellCurvatures : ∀ cell, Metric.Curvature.Expressions (cellConnections cell)}
  {cellParameters : Fin cellCount → Rational} {cellDensities : Fin cellCount → RationalFunction 2}
  {cellFactors : ∀ cell, DeterminantFactor.Factorization
    (cellMetrics cell) (cellParameters cell) (cellDensities cell)}
  (cellScaled : ∀ cell, Metric.Connection.Scaled (cellCurvatures cell) (cellFactors cell))
  (boxes : Fin cellCount → Box) (horizontal vertical : Fin cellCount → Nat → Sparse Rational 2)
  (regions : Fin cellCount → RationalMap) (regionPartials : ∀ cell, RationalMap.Expressions (regions cell))
  (families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell))
  (areaScales : Fin cellCount → Rational) (areaPrograms : VectorData CachedProgram cellCount)
  (sidePrograms : VectorData (VectorData RefinementProgram 4) cellCount)
  (curvatureSources : Metric.Connection.Scaled.Sources cellScaled boxes horizontal vertical regions regionPartials
    families areaScales areaPrograms sidePrograms)
  {vertexCount : Nat} (meshCells : VectorData (IndexedQuadrilateral vertexCount) cellCount)
  {cellWord : List (Fin cellCount)}
  (area : Family.SourceComparison.SumComparison curvatureSources.bank cellWord)
  (cellCurves : VectorData (VectorData RationalCurve 4) cellCount)
  (cellDifferentials : Family.SourceComparison.Differentials cellCurves)
  (cellHeads : VectorData (VectorData CoherentNamed 4) cellCount)
  (cellHeadOriginal : ∀ cell slot, (cellHeads.get cell).get slot = ((sidePrograms.get cell).get slot).output)
  (cellViews : VectorData (VectorData GeometricApproximation 4) cellCount)
  (cellViewsOriginal : ∀ cell slot, (cellViews.get cell).get slot = ((sidePrograms.get cell).get slot).geometric)
  {Vertex : Type} {Step : Vertex → Vertex → Type} {Included : Vertex → Prop}
  {start : Vertex} {vertices : List Vertex} (walk : Purelib.Data.List.Path Step Included start vertices)
  (active : ∀ {first last}, Step first last → Fin cellCount × Fin 4)
  (labels : Fin 3 → Fin cellCount × Fin 4)
  (walkOriginal : walk.readSteps active = List.ofFn labels)
  (collapsed : List (Fin cellCount × Fin 4))
  (collapsedGeometry : ∀ occurrence ∈ collapsed,
    Metric.Connection.Scaled.Sources.CollapsedGeometry (boxes := boxes) (maps := regions)
      (expressions := regionPartials) occurrence.1 occurrence.2)
  (collapsedAdmitted : ∀ occurrence ∈ collapsed,
    (Family.SourceComparison.occurrenceProgram sidePrograms occurrence).Admits (fun _ => 0))
  (pairs : List ((Fin cellCount × Fin 4) × (Fin cellCount × Fin 4)))
  (incidence : List.Perm (Family.SourceComparison.occurrences meshCells cellWord)
    ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
  (seamOpposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite meshCells cellCurves cellDifferentials pair)
  {metric : Metric.Field} {metricPartials : Metric.Field.Expressions metric}
  {connectionExpressions : Metric.Connection.Expressions metric metricPartials}
  {curvature : Metric.Curvature.Expressions connectionExpressions} {density : RationalFunction 2}
  (factor : DeterminantFactor.Factorization metric parameter density)
  (scaled : Metric.Connection.Scaled curvature factor)
  (cellAdmitted : ∀ cell slot, ((sidePrograms.get cell).get slot).Admits
    (RationalForm.coefficient scaled.forms ((cellCurves.get cell).get slot) ((cellDifferentials.get cell).get slot)))
  (sideCurves : Fin 3 → RationalCurve) (sideData : ∀ position, (sideCurves position).Differential)
  (accelerations : ∀ position, (sideData position).tangentCurve.Differential)
  (cellPoint : ∀ position time, 0 ≤ time → time ≤ 1 →
    (sideCurves position).point time = ((cellCurves.get (labels position).1).get (labels position).2).point time)
  (cellTangent : ∀ position time, 0 ≤ time → time ≤ 1 → (sideData position).tangent time =
    ((cellDifferentials.get (labels position).1).get (labels position).2).tangent time)
  (points : Fin 3 → Rational → Point Rational)
  (pointOriginal : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (⟨((sideCurves position).point (0 + (1 - 0) * unit)).re,
      ((sideCurves position).point (0 + (1 - 0) * unit)).im⟩ : Point Rational) = points position unit)
  (sideDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (sideCurves position).denominatorAt (0 + (1 - 0) * unit) ≠ 0)
  (sideNonzero : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
    (sideData position).tangent (0 + (1 - 0) * unit) ≠ 0)
  (metricDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points position unit))
  (pointData : ∀ position unit lower upper,
    Metric.Field.Differential metric (points position unit) (metricDomains position unit lower upper))
  (partialsRetained : ∀ position unit lower upper, (pointData position unit lower upper).expressions = metricPartials)
  (connections : ∀ position unit lower upper, Metric.Connection (pointData position unit lower upper))
  (differentials : ∀ position unit lower upper, Metric.Connection.Differential connectionExpressions
    (pointData position unit lower upper) (partialsRetained position unit lower upper)
      (connections position unit lower upper))
  (sideChanges : ∀ position unit lower upper,
    Pair.ParameterMap Rational (pointData position unit lower upper).form.determinant parameter)
  (sideFrames : ∀ position unit lower upper,
    Gram.Frame (pointData position unit lower upper).form (sideChanges position unit lower upper)
      (⟨1, 0⟩ : Point Rational))
  (sideParameter : ∀ position unit lower upper,
    (sideChanges position unit lower upper).factor = density.eval (Point.environment (points position unit)))
  (sidePositions : ∀ position unit lower upper,
    Geodesic.Source.Framed.PositionEquation (sideData position) (targets (side position))
      (sideFrames position unit lower upper) unit)
  (sideTangents : ∀ position unit lower upper,
    Geodesic.Source.Framed.TangentEquation (sideData position) (accelerations position)
      (targets (side position)) (connections position unit lower upper) (sideFrames position unit lower upper) unit)
  (intrinsicPrograms : Fin 3 → RefinementProgram)
  (intrinsicAdmitted : ∀ position, (intrinsicPrograms position).Admits
    (Geodesic.curveExpression factor connectionExpressions (sideData position)
      (accelerations position) 0 1))
  (intrinsicObservations : ∀ position, (intrinsicPrograms position).Observation)
  (connectionObservations : ∀ position,
    (Family.SourceComparison.occurrenceProgram sidePrograms (labels position)).Observation)
  (intrinsicWhole : Sum.ObservedFold (fun position => (intrinsicObservations position).output)
    (fun position => (intrinsicObservations position).geometric) [0, 1, 2])
  (angularSides : Sum.ObservedFold (fun position => (observations (side position)).output)
    (fun position => (observations (side position)).geometric) [0, 1, 2])
  (connectionWhole : Sum.ObservedFold (fun position => (connectionObservations position).output)
    (fun position => (connectionObservations position).geometric) [0, 1, 2])
  (exteriorWhole : Sum.ObservedFold (fun position => (observations (exterior position)).output)
    (fun position => (observations (exterior position)).geometric) [0, 1, 2])
  (positiveCurvature : CoherentNamed) (positiveOriginal : positiveCurvature = CoherentNamed.neg area.area)
  (half : CoherentNamed) (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name periodView.1.name)
  (cornerHeads : Fin 3 → CoherentNamed) (cornerViews : Fin 3 → GeometricApproximation)
  (cornerOriginal : ∀ position, cornerHeads position =
    CoherentNamed.add half (CoherentNamed.neg (observations (exterior position)).output))
  (cornerWhole : Sum.ObservedFold cornerHeads cornerViews [0, 1, 2])
  (excess : CoherentNamed) (excessOriginal : excess = CoherentNamed.add cornerWhole.1 (CoherentNamed.neg half))

include cellScaled boxes horizontal vertical regions regionPartials families areaScales areaPrograms sidePrograms
  curvatureSources meshCells area cellCurves cellDifferentials cellHeads cellHeadOriginal cellViews cellViewsOriginal
  walk active labels walkOriginal collapsed collapsedGeometry collapsedAdmitted pairs incidence seamOpposite factor
  scaled cellAdmitted sideCurves sideData accelerations cellPoint cellTangent points pointOriginal sideDomains
  sideNonzero metricDomains pointData partialsRetained connections differentials sideChanges sideFrames sideParameter
  sidePositions sideTangents intrinsicPrograms intrinsicAdmitted intrinsicObservations connectionObservations
  intrinsicWhole angularSides connectionWhole exteriorWhole positiveCurvature positiveOriginal half twiceHalf
  cornerHeads cornerViews cornerOriginal cornerWhole excess excessOriginal

/-- Genuine mapped curvature and framed boundary sources equal the same retained three-corner excess.

The original curvature-certified Green bank sews its active connection
word using actual reversed seams and separately certified collapsed
sides. Real side point and tangent readbacks transport its admissions;
the original framed geodesic law consumes all supplied complete
observations and actual image first jets. The independently calibrated
six-source word gives the period. Finally the same half-minus-exterior
corner heads cancel through their original whole folds. No Stokes,
source-period or face-excess comparison is supplied as a premise.
-/
@[noinline] def curvature_geodesic_excess :
    NamedEquivalent excess.name (CoherentNamed.add positiveCurvature intrinsicWhole.1).name := by
  let connectionPrograms := fun position => Family.SourceComparison.occurrenceProgram sidePrograms (labels position)
  have connectionAdmitted (position : Fin 3) : (connectionPrograms position).Admits (fun unit =>
      RationalForm.coefficient scaled.forms (sideCurves position) (sideData position)
        (0 + (1 - 0) * unit) * (⟨1 - 0, 0⟩ : Canonical)) := by
    apply (cellAdmitted (labels position).1 (labels position).2).congr
    intro time lower upper
    have value := RationalForm.coefficient_of_point_scaled_tangent scaled.forms
      ((cellDifferentials.get (labels position).1).get (labels position).2) (sideData position) time time 1
      (cellPoint position time lower upper) ((cellTangent position time lower upper).trans
        (Purelib.Data.Gaussian.Basic.mul_one _).symm)
    have timeOriginal : (0 + (1 - 0) * time : Rational) = time := by ring1
    have width : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide
    rewrite [timeOriginal, width]
    exact (value.trans (Purelib.Data.Gaussian.Basic.mul_one _)).symm.trans
      (Purelib.Data.Gaussian.Basic.mul_one _).symm

  have intrinsicOriginal := RefinementProgram.observedFold_output intrinsicPrograms intrinsicObservations
    ([0, 1, 2] : List (Fin 3)) intrinsicWhole
  have angularOriginal := RefinementProgram.observedFold_output (fun position => programs (side position))
    (fun position => observations (side position)) ([0, 1, 2] : List (Fin 3)) angularSides
  have connectionOriginal := RefinementProgram.observedFold_output connectionPrograms connectionObservations
    ([0, 1, 2] : List (Fin 3)) connectionWhole
  have sourceOriginal : connectionWhole.1 = RefinementProgram.outputSum
      ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram sidePrograms)) := by
    rewrite [walkOriginal, Purelib.Data.List.OfFn.Basic.map_ofFn]
    exact connectionOriginal
  let stokes := curvatureSources.sewn_path_ofObservations meshCells area scaled.forms cellCurves cellDifferentials
    cellAdmitted cellHeads cellHeadOriginal cellViews cellViewsOriginal walk active collapsed collapsedGeometry
    collapsedAdmitted pairs incidence seamOpposite connectionWhole.1 sourceOriginal
  have imageDomains (position : Fin 3) (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
      (images (side position)).2.1.curve.denominatorAt (0 + (1 - 0) * unit) ≠ 0 := by
    have timeOriginal : (0 + (1 - 0) * unit : Rational) = unit := by ring1
    rewrite [timeOriginal]
    exact (images (side position)).defined unit (sourceDefined (side position) ⟨unit, lower, upper⟩)
      (matrixDefined (side position) ⟨unit, lower, upper⟩)
  let boundary := Geodesic.Source.Framed.sum (fun _ : Fin 3 => metric)
    (fun _ => metricPartials) (fun _ => connectionExpressions) (fun _ => curvature) (fun _ => density)
    (fun _ => factor) sideCurves (fun position => (images (side position)).2.1.curve) sideData accelerations
    (fun _ => 0) (fun _ => 1) (fun position => targets (side position)) points pointOriginal sideDomains
    imageDomains sideNonzero metricDomains pointData partialsRetained connections differentials sideChanges
    sideFrames sideParameter sidePositions sideTangents (fun _ => scaled) intrinsicPrograms
    (fun position => programs (side position)) connectionPrograms intrinsicAdmitted
    (fun position => admitted (side position)) connectionAdmitted intrinsicObservations
    (fun position => observations (side position)) connectionObservations [0, 1, 2]
    intrinsicWhole.1 angularSides.1 connectionWhole.1 intrinsicOriginal angularOriginal connectionOriginal
  have addition : NamedEquivalent intrinsicWhole.1.name
      (CoherentNamed.add angularSides.1 connectionWhole.1).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      boundary.property.1 (congrArg₂ CoherentNamed.add boundary.property.2.1 boundary.property.2.2))
        boundary.val.equivalent
  have zero : NamedEquivalent (CoherentNamed.add positiveCurvature connectionWhole.1).name
      (CoherentNamed.Coherence.exact 0).name := by
    have negative := Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent positiveCurvature.name head.name) (NamedEquivalent.refl _) positiveOriginal
    exact (Congruence.coherentAdd_respects positiveCurvature (CoherentNamed.neg area.area)
      connectionWhole.1 area.area negative stokes.symm).trans (Neg.coherentAdd_neg_left area.area)
  let physicalAngular :=
    (Congruence.coherentAdd_respects positiveCurvature positiveCurvature intrinsicWhole.1
      (CoherentNamed.add angularSides.1 connectionWhole.1) (NamedEquivalent.refl _) addition).trans
      ((Congruence.coherentAdd_respects positiveCurvature positiveCurvature
        (CoherentNamed.add angularSides.1 connectionWhole.1) (CoherentNamed.add connectionWhole.1 angularSides.1)
        (NamedEquivalent.refl _) (Add.coherentAdd_comm angularSides.1 connectionWhole.1)).trans
        ((Add.coherentAdd_assoc positiveCurvature connectionWhole.1 angularSides.1).symm.trans
          ((Congruence.coherentAdd_respects (CoherentNamed.add positiveCurvature connectionWhole.1)
            (CoherentNamed.Coherence.exact 0) angularSides.1 angularSides.1 zero (NamedEquivalent.refl _)).trans
              (Add.coherentAdd_zero_left angularSides.1))))
  let heads := fun index => (observations index).output
  let views := fun index => (observations index).geometric
  let groupedWord : List (Fin 6) := [0, 2, 4, 5, 1, 3]
  let grouped := Sum.sumList (groupedWord.map heads)
  let groupedView := Sum.geometricList (groupedWord.map views)
  have permutation : List.Perm JacobianTriangle.word groupedWord := by
    let checked := Permutation.certify ([0, 1, 2, 3, 4, 5] : List (Fin 6)) [0, 2, 4, 5, 1, 3]
    have success : (match checked with | .ok _ => true | .error _ => false) = true := by decide
    cases outcome : checked with
    | ok certificate => exact certificate.permutation
    | error invalid => rewrite [outcome] at success; cases success
  let groupedCompared := Sum.equivalent_geometric_ofHeadComparisons heads views
    (fun index => (observations index).comparison) groupedWord grouped groupedView rfl rfl
  let reordered := Sum.reordering_ofComparisons heads views permutation whole.1 grouped whole.2.1 groupedView
    whole.2.2.property.1 rfl whole.2.2.property.2 rfl whole.2.2.val groupedCompared
  let split := Sum.append_ofObservations heads [0, 2, 4] [5, 1, 3] angularSides.1 exteriorWhole.1 grouped
    angularSides.2.2.property.1 exteriorWhole.2.2.property.1 rfl
  let period := admitted_period
    (positive := positive) (formPositive := formPositive) (triangle := triangle)
    (referenceFrame := referenceFrame) (changePositive := changePositive) (curves := curves)
    (rays := rays) (raw := raw) (sideFactor := sideFactor)
    (exteriorFactor := exteriorFactor) (sidePositive := sidePositive) (exteriorPositive := exteriorPositive)
    (sideValue := sideValue) (exteriorValue := exteriorValue) (rawPath := rawPath)
    (matrices := matrices) (images := images) (targets := targets)
    (scans := scans) (bases := bases) (coframe := coframe)
    (sourceDefined := sourceDefined) (baseDefined := baseDefined) (matrixDefined := matrixDefined)
    (matrixReading := matrixReading) (forms := forms) (changes := changes)
    (frames := frames) (frameReading := frameReading) (first := first)
    (mixed := mixed) (last := last) (coefficients := coefficients)
    (lowerA := lowerA) (lowerD := lowerD) (ceiling := ceiling)
    (positiveA := positiveA) (positiveD := positiveD) (ceilingNonnegative := ceilingNonnegative)
    (bounds := bounds) (baseMeetings := baseMeetings) (rayFactors := rayFactors)
    (rayPositive := rayPositive) (rayMeetings := rayMeetings) (banks := banks)
    (chords := chords) (coverScans := coverScans) (coverIntervals := coverIntervals)
    (coverOriginal := coverOriginal) (rootPartials := rootPartials) (rootPartialsOriginal := rootPartialsOriginal)
    (rawOriginal := rawOriginal) (programs := programs) (admitted := admitted)
    (observations := observations) (leafObservations := leafObservations) (chordPrograms := chordPrograms)
    (chordAdmitted := chordAdmitted) (chordObservations := chordObservations) (partials := partials)
    (partialsOriginal := partialsOriginal) (pivots := pivots) (transverses := transverses)
    (pivotDerivatives := pivotDerivatives) (transverseDerivatives := transverseDerivatives)
    (pivotsOriginal := pivotsOriginal)
    (transversesOriginal := transversesOriginal) (pivotDerivativesOriginal := pivotDerivativesOriginal)
    (transverseDerivativesOriginal := transverseDerivativesOriginal)
    (values := values) (radii := radii) (factors := factors)
    (radiiOriginal := radiiOriginal) (factorsOriginal := factorsOriginal) (common := common)
    (commonAdmitted := commonAdmitted) (positions := positions) (positionsOriginal := positionsOriginal)
    (leafFolds := leafFolds) (chordFolds := chordFolds) (reciprocal := reciprocal)
    (reciprocalOriginal := reciprocalOriginal) (normalized := normalized) (occurrences := occurrences)
    (inventory := inventory) (normalizedOriginal := normalizedOriginal) (leafWords := leafWords)
    (leafWordsOriginal := leafWordsOriginal) (parts := parts) (radial := radial)
    (tables := tables) (cellPrograms := cellPrograms) (cellProgramsOriginal := cellProgramsOriginal)
    (cellObservations := cellObservations) (rowWords := rowWords) (rowWordsOriginal := rowWordsOriginal)
    (rowFolds := rowFolds) (cells := cells) (cellsOriginal := cellsOriginal)
    (cellFolds := cellFolds) (canonical := canonical) (periodProgram := periodProgram)
    (periodOriginal := periodOriginal) (periodView := periodView) (periodOutput := periodOutput)
    (periodGeometric := periodGeometric) (initials := initials) (terminals := terminals)
    (initialCompared := initialCompared) (terminalCompared := terminalCompared) (periodCompared := periodCompared)
    (whole := whole)
  let geometric := (Congruence.coherentAdd_respects
    (CoherentNamed.add positiveCurvature intrinsicWhole.1) angularSides.1 exteriorWhole.1 exteriorWhole.1
    physicalAngular (NamedEquivalent.refl _)).trans ((reordered.trans split).symm.trans period)
  have ordered : NamedEquivalent (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (observations (exterior position)).output))).name exteriorWhole.1.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent
      (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
        (fun position => (observations (exterior position)).output))).name head.name)
      exteriorWhole.2.2.property.1) (NamedEquivalent.refl _)
  exact Geodesic.Source.excess_of_period
    (CoherentNamed.add positiveCurvature intrinsicWhole.1) exteriorWhole.1 half periodView.1
    twiceHalf geometric (fun position => (observations (exterior position)).output)
    cornerHeads ordered cornerOriginal cornerWhole.1 cornerWhole.2.2.property.1 excess excessOriginal

end Curvature

end AdmittedSources

end

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Plane.Metric.Field
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Chain
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Riemann.Periods
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (CoverSources)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources (Chords)

open Purelib.Geometry.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Data.List

set_option genInjectivity false in
/-- Actual retained construction inputs for one face's curvature, intrinsic and corner source comparison.

The six original ray/coframe paths and admitted angular source caches,
original mapped Green bank with its genuine active/collapsed/internal
inventory, and true physical side metric/C2 data remain stored owners.
All programmes, complete observations, derivative tables and ordered whole
folds are supplied existing values. No desired local source, period,
Stokes or excess comparison is a field. Physical coverage of an intended
face is separate evidence; this object concerns the supplied local region
and its actual ordered boundary word.
-/
structure PhysicalInputs (parameter : Rational) where
  /- Original six-path geometry and genuine pointwise coframes. -/
  /-- The original quadratic parameter is strictly positive. -/
  positive : 0 < parameter
  /-- The original reference Gram form. -/
  form : Gram Rational
  /-- The original reference vertex a. -/
  a : Point Rational
  /-- The original reference vertex b. -/
  b : Point Rational
  /-- The original reference vertex c. -/
  c : Point Rational
  /-- The retained original axis. -/
  axis : Point Rational
  /-- The original positive reference-to-coframe parameter map. -/
  change : Pair.ParameterMap Rational form.determinant parameter
  /-- The original reference form is positive. -/
  formPositive : form.Positive
  /-- The original oriented reference triangle and its retained corner caches. -/
  triangle : Dissection form a b c
  /-- The original reference frame at its same retained axis and parameter map. -/
  referenceFrame : Gram.Frame form change axis
  /-- The genuine original change positive certificate. -/
  changePositive : 0 < change.factor
  /-- The six original chronological side and exterior ray curves. -/
  curves : Fin 6 → RationalCurve
  /-- The supplied complete preparations of those same original ray curves. -/
  rays : ∀ index, Prepared (curves index) 0 1
  /-- The independent original ray comparisons, including their full signed lifts. -/
  raw : ∀ index, Comparison (rays index).edge parameter
  /-- The retained original side factor. -/
  sideFactor : Fin 3 → Rational → Rational
  /-- The retained original exterior factor. -/
  exteriorFactor : Fin 3 → Rational
  /-- The genuine original side positive certificate. -/
  sidePositive : ∀ position time, (raw (side position)).interval.Contains time → 0 < sideFactor position time
  /-- The genuine original exterior positive certificate. -/
  exteriorPositive : ∀ position, 0 < exteriorFactor position
  /-- The retained original side value. -/
  sideValue : ∀ position time, Path.value (rays (side position)).edge parameter time =
      let vector := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (sideFactor position time) ⟨vector.x, vector.y⟩
  /-- The retained original exterior value. -/
  exteriorValue : ∀ position time, Path.value (rays (exterior position)).edge parameter time =
      let first := transform referenceFrame.map.matrix (opposite (triangle.rightVectorAt position))
      let last := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
      Pair.scale (exteriorFactor position)
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩
  /-- The original closed chronological ray incidence and both unchanged outer phases. -/
  rawPath : PathBoundary.PathEndpoints (fun index => (raw index).traversal.initial.direction)
      (fun index => (raw index).traversal.terminal.direction) JacobianTriangle.word
      (raw 0).traversal.initial.direction (raw 0).traversal.initial.direction
  /-- The six retained coframe matrix expressions. -/
  matrices : Fin 6 → Matrix (RationalFunction 2)
  /-- The original matrix-image constructions at those same ray preparations. -/
  images : ∀ index, (rays index).MatrixImage (matrices index)
  /-- The supplied complete original image preparations. -/
  targets : ∀ index, Prepared (images index).2.1.curve 0 1
  /-- The independent original image scans, including open endpoint carries. -/
  scans : ∀ index, Comparison (targets index).edge parameter
  /-- The original positional base maps, distinct from their ray fields. -/
  bases : Fin 6 → RationalMap
  /-- The original pointwise coframe matrix values. -/
  coframe : Point Rational → Matrix Rational
  /-- The actual original source defined domains on the unit interval. -/
  sourceDefined : ∀ index (time : UnitTime), (curves index).denominatorAt time.val ≠ 0
  /-- The actual original base defined domains on the unit interval. -/
  baseDefined : ∀ index (time : UnitTime), (bases index).Defined (⟨time.val, 0⟩ : Point Rational)
  /-- The actual original matrix defined domains on the unit interval. -/
  matrixDefined : ∀ index (time : UnitTime), Matrix.RationalFunctions.Defined (matrices index)
      (Point.environment (⟨time.val, 0⟩ : Point Rational))
  /-- The retained original matrix reading. -/
  matrixReading : ∀ index (time : UnitTime), Matrix.RationalFunctions.eval
      (Point.environment (⟨time.val, 0⟩ : Point Rational)) (matrices index) =
        coframe ((bases index).eval (⟨time.val, 0⟩ : Point Rational))
  /-- The original pointwise metric Gram forms along the six base paths. -/
  forms : Fin 6 → UnitTime → Gram Rational
  /-- The retained original changes. -/
  changes : ∀ index time, Pair.ParameterMap Rational (forms index time).determinant parameter
  /-- The retained pointwise frames for those same forms and parameter maps. -/
  frames : ∀ index time, Gram.Frame (forms index time) (changes index time) (⟨1, 0⟩ : Point Rational)
  /-- The retained original frame reading. -/
  frameReading : ∀ index time,
      coframe ((bases index).eval (⟨time.val, 0⟩ : Point Rational)) = (frames index time).map.matrix
  /-- The retained original first. -/
  first : Fin 6 → Rational → Rational
  /-- The retained original mixed. -/
  mixed : Fin 6 → Rational → Rational
  /-- The retained original last. -/
  last : Fin 6 → Rational → Rational
  /-- The retained original coefficients. -/
  coefficients : ∀ index time, (forms index time).matrix.a = first index time.val ∧
      (forms index time).matrix.b = mixed index time.val ∧ (changes index time).factor = last index time.val
  /-- The retained original lower a. -/
  lowerA : Rational
  /-- The retained original lower d. -/
  lowerD : Rational
  /-- The retained original ceiling. -/
  ceiling : Rational
  /-- The genuine original positive a certificate. -/
  positiveA : 0 < lowerA
  /-- The genuine original positive d certificate. -/
  positiveD : 0 < lowerD
  /-- The retained original ceiling nonnegative. -/
  ceilingNonnegative : 0 ≤ ceiling
  /-- The retained original bounds. -/
  bounds : ∀ index (time : UnitTime), lowerA ≤ first index time.val ∧ lowerD ≤ last index time.val ∧
      mixed index time.val ^ 2 ≤ ceiling
  /-- The retained original base meetings. -/
  baseMeetings : ∀ index, (bases index).eval (⟨1, 0⟩ : Point Rational) =
      (bases (JacobianTriangle.successor index)).eval (⟨0, 0⟩ : Point Rational)
  /-- The retained original ray factors. -/
  rayFactors : Fin 6 → Rational
  /-- The genuine original ray positive certificate. -/
  rayPositive : ∀ index, 0 < rayFactors index
  /-- The retained original ray meetings. -/
  rayMeetings : ∀ index, (rays (JacobianTriangle.successor index)).chartPoint 0 =
      ⟨rayFactors index * ((rays index).chartPoint 1).x, rayFactors index * ((rays index).chartPoint 1).y⟩
  /- Original admitted angular sources, canonical endpoints and saved folds. -/
  /-- The retained original intervals. -/
  intervals : Fin 6 → Interval.Bounds
  /-- The retained original covers. -/
  covers : ∀ index, Path.Cover (targets index).edge (intervals index)
  /-- The retained original leaves. -/
  leaves : ∀ index, List (Path.Cover.Leaf (targets index).edge)
  /-- The retained original physical. -/
  physical : ∀ index, Fin (leaves index).length → Partition.Interval
  /-- The retained original raw expressions. -/
  rawExpressions : Fin 6 → RationalPolynomial
  /-- The retained original floors. -/
  floors : Fin 6 → Rational
  /-- The retained original uppers. -/
  uppers : Fin 6 → Rational
  /-- The retained original numerator factors. -/
  numeratorFactors : Fin 6 → Rational
  /-- The existing cover-source banks over the same image preparations and covers. -/
  banks : ∀ index, CoverSources (targets index) (intervals index) (covers index) (leaves index)
      (physical index) (rawExpressions index) (floors index) (uppers index) (numeratorFactors index)
  /-- The retained original chord constructions for those same source banks. -/
  chords : ∀ index, Chords (banks index) parameter
  /-- The retained original cover scans. -/
  coverScans : ∀ index, Comparison (targets index).edge parameter
  /-- The retained original cover intervals. -/
  coverIntervals : ∀ index, (coverScans index).interval = intervals index
  /-- The exact original construction equation for the retained cover. -/
  coverOriginal : ∀ index, covers index = Eq.ndrec (motive := fun span => Path.Cover (targets index).edge span)
      (coverScans index).traversal.cover (coverIntervals index)
  /-- The retained original root partials. -/
  rootPartials : Fin 6 → VectorData CoordinatePolynomial 2
  /-- The exact original construction equation for the retained root partials. -/
  rootPartialsOriginal : ∀ index, rootPartials index = (targets index).edge.derivatives
  /-- The exact original construction equation for the retained raw. -/
  rawOriginal : ∀ index, rawExpressions index = (targets index).turningExpression (rootPartials index) parameter
  /-- The six original angular and exterior programmes. -/
  programs : Fin 6 → RefinementProgram
  /-- Admissions of the same six programmes to their actual original turning coefficients. -/
  admitted : ∀ index, (programs index).Admits ((targets index).turningCoefficient parameter)
  /-- The six complete original programme observations. -/
  observations : ∀ index, (programs index).Observation
  /-- The complete original cover-leaf observations. -/
  leafObservations : ∀ index leaf, ((banks index).sources.get leaf).program.Observation
  /-- The original chord programmes at their genuine retained preparations. -/
  chordPrograms : ∀ index, Fin (leaves index).length → RefinementProgram
  /-- The retained original chord admitted. -/
  chordAdmitted : ∀ index leaf, (chordPrograms index leaf).Admits
      (((chords index).preparations.get leaf).turningCoefficient parameter)
  /-- The complete original chord-programme observations. -/
  chordObservations : ∀ index leaf, (chordPrograms index leaf).Observation
  /-- The retained original partials. -/
  partials : ∀ index, Fin (leaves index).length → Fin 2 → VectorData CoordinatePolynomial 2
  /-- The exact original construction equation for the retained partials. -/
  partialsOriginal : ∀ index leaf side,
      partials index leaf side = ((chords index).pairedPreparations leaf side).edge.derivatives
  /-- The retained original pivots. -/
  pivots : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained original transverses. -/
  transverses : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained original pivot derivatives. -/
  pivotDerivatives : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The retained original transverse derivatives. -/
  transverseDerivatives : ∀ index, Fin (leaves index).length → Fin 2 → CoordinatePolynomial
  /-- The exact original construction equation for the retained pivots. -/
  pivotsOriginal : ∀ index leaf side, pivots index leaf side = if ((chords index).cell leaf).axis then
      ((chords index).pairedPreparations leaf side).edge.imagPart else
        ((chords index).pairedPreparations leaf side).edge.realPart
  /-- The exact original construction equation for the retained transverses. -/
  transversesOriginal : ∀ index leaf side, transverses index leaf side = if ((chords index).cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) ((chords index).pairedPreparations leaf side).edge.realPart else
        ((chords index).pairedPreparations leaf side).edge.imagPart
  /-- The exact original construction equation for the retained pivot derivatives. -/
  pivotDerivativesOriginal : ∀ index leaf side,
      pivotDerivatives index leaf side = Dense.Derivative.derivative (pivots index leaf side)
  /-- The exact original construction equation for the retained transverse derivatives. -/
  transverseDerivativesOriginal : ∀ index leaf side,
      transverseDerivatives index leaf side = Dense.Derivative.derivative (transverses index leaf side)
  /-- The retained original quotient value and derivative bounds. -/
  values : ∀ index leaf side, Quotient.Values (transverses index leaf side) (pivots index leaf side)
      (transverseDerivatives index leaf side) (pivotDerivatives index leaf side)
        ((chords index).pairedIntervals leaf side)
  /-- The retained original radii. -/
  radii : ∀ index, Fin (leaves index).length → Rational
  /-- The retained original factors. -/
  factors : ∀ index, Fin (leaves index).length → Rational
  /-- The exact original construction equation for the retained radii. -/
  radiiOriginal : ∀ index leaf, radii index leaf = (values index leaf 0).numeratorBounds.value /
      ((chords index).cell leaf).pivotCertificate.squaredFloor + 1
  /-- The exact original construction equation for the retained factors. -/
  factorsOriginal : ∀ index leaf, factors index leaf = 1 / (2 * radii index leaf)
  /-- The retained original common. -/
  common : ∀ index, Fin (leaves index).length → RefinementProgram
  /-- The retained original common admitted. -/
  commonAdmitted : ∀ index leaf, (common index leaf).Admits (fun time =>
      (⟨2 * radii index leaf / (1 + parameter * (-radii index leaf + 2 * radii index leaf * time) ^ 2), 0⟩ : Canonical))
  /-- The retained original positions. -/
  positions : ∀ index, List (Fin (leaves index).length)
  /-- The exact original construction equation for the retained positions. -/
  positionsOriginal : ∀ index, positions index = (chords index).positions
  /-- The supplied original ordered leaf observation folds. -/
  leafFolds : ∀ index, Sum.ObservedFold (fun leaf => (leafObservations index leaf).output)
      (fun leaf => (leafObservations index leaf).geometric) (positions index)
  /-- The supplied original ordered chord observation folds. -/
  chordFolds : ∀ index, Sum.ObservedFold (fun leaf => (chordObservations index leaf).output)
      (fun leaf => (chordObservations index leaf).geometric) (positions index)
  /-- The retained original reciprocal. -/
  reciprocal : Rational
  /-- The exact original construction equation for the retained reciprocal. -/
  reciprocalOriginal : reciprocal = (1 - 0 : Rational)⁻¹
  /-- The retained original normalized. -/
  normalized : Fin 6 → List Partition.Interval
  /-- The retained original occurrences. -/
  occurrences : ∀ index, Fin (normalized index).length → Fin (leaves index).length
  /-- The retained original inventory. -/
  inventory : ∀ index, positions index = List.ofFn (occurrences index)
  /-- The exact original construction equation for the retained normalized. -/
  normalizedOriginal : ∀ index (leaf : Fin (normalized index).length),
      (normalized index)[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨0, 1⟩ reciprocal reciprocalOriginal
        (physical index (occurrences index leaf))
  /-- The retained original leaf words. -/
  leafWords : Fin 6 → List RefinementProgram
  /-- The exact original construction equation for the retained leaf words. -/
  leafWordsOriginal : ∀ index,
      leafWords index = (positions index).map (fun leaf => ((banks index).sources.get leaf).program)
  /-- The retained original parts. -/
  parts : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      AxisPartition 0 1 (cuts ((chords index).first leaf) ((chords index).last leaf))
  /-- The existing radial-cell programmes, with their original partition and endpoint parents. -/
  radial : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      CellPrograms ((chords index).curves leaf) ((chords index).first leaf) ((chords index).last leaf)
        parameter ((parts index).get leaf)
  /-- The retained original tables. -/
  tables : ∀ index, CellPrograms.Tables (radial index)
  /-- The retained original radial-cell programme columns. -/
  cellPrograms : ∀ index, DependentVector fun leaf : Fin (leaves index).length =>
      VectorData RefinementProgram ((parts index).get leaf).count
  /-- The exact original construction equation for the retained cell programs. -/
  cellProgramsOriginal : ∀ index leaf,
      (cellPrograms index).get leaf = (CellPrograms.Tables.programs (radial index) (tables index)).get leaf
  /-- The complete original radial-cell observations. -/
  cellObservations : ∀ index (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index)),
        (((cellPrograms index).get cell.1) cell.2).Observation
  /-- The retained original row words. -/
  rowWords : ∀ index, Fin (leaves index).length → List RefinementProgram
  /-- The exact original construction equation for the retained row words. -/
  rowWordsOriginal : ∀ index leaf, rowWords index leaf = List.ofFn ((cellPrograms index).get leaf)
  /-- The supplied original per-leaf radial observation folds. -/
  rowFolds : ∀ index leaf, Sum.ObservedFold (fun cell => (cellObservations index ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations index ⟨leaf, cell⟩).geometric)
        (List.ofFn fun cell : Fin ((parts index).get leaf).count => cell)
  /-- The retained original cells. -/
  cells : ∀ index, List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index))
  /-- The exact original construction equation for the retained cells. -/
  cellsOriginal : ∀ index, cells index = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := (chords index).first) (finishes := (chords index).last) (parts index) (chords index).positions
  /-- The supplied original whole radial-cell observation folds. -/
  cellFolds : ∀ index, Sum.ObservedFold (fun cell => (cellObservations index cell).output)
      (fun cell => (cellObservations index cell).geometric) (cells index)
  /-- The original canonical period source in the same positive quadratic parameter. -/
  canonical : Source parameter
  /-- The retained original canonical period programme. -/
  periodProgram : CertifiedProgram.Program periodOperations
  /-- The exact original construction equation for the retained period. -/
  periodOriginal : periodProgram = canonical.periodProgram
  /-- The same original period head and geometric cache. -/
  periodView : CoherentNamed × GeometricApproximation
  /-- The retained original period output. -/
  periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word
  /-- The retained original period geometric. -/
  periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word
  /-- The original complete initial endpoint observations. -/
  initials : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.initial.direction
  /-- The original complete terminal endpoint observations. -/
  terminals : ∀ index, Endpoint.Observation canonical periodView (scans index).traversal.terminal.direction
  /-- The paid original initial endpoint-to-geometric comparisons. -/
  initialCompared : ∀ index, NamedEquivalent (initials index).fold.1.name
      (PeriodMatrix.geometricNamed (initials index).fold.2).name
  /-- The paid original terminal endpoint-to-geometric comparisons. -/
  terminalCompared : ∀ index, NamedEquivalent (terminals index).fold.1.name
      (PeriodMatrix.geometricNamed (terminals index).fold.2).name
  /-- The paid original period-to-geometric comparison. -/
  periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name
  /-- The retained ordered observation fold of the same six source programmes. -/
  whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) JacobianTriangle.word
  /- Original curvature filling, physical side jets and intrinsic/corner source folds. -/
  /-- The original finite number of Green cells in this local filling. -/
  cellCount : Nat
  /-- The original metric fields of the retained Green cells. -/
  cellMetrics : Fin cellCount → Metric.Field
  /-- The retained original cell partials. -/
  cellPartials : ∀ cell, Metric.Field.Expressions (cellMetrics cell)
  /-- The retained original cell connections. -/
  cellConnections : ∀ cell, Metric.Connection.Expressions (cellMetrics cell) (cellPartials cell)
  /-- The retained original cell curvatures. -/
  cellCurvatures : ∀ cell, Metric.Curvature.Expressions (cellConnections cell)
  /-- The retained original cell parameters. -/
  cellParameters : Fin cellCount → Rational
  /-- The retained original cell densities. -/
  cellDensities : Fin cellCount → RationalFunction 2
  /-- The retained original cell factors. -/
  cellFactors : ∀ cell, DeterminantFactor.Factorization
      (cellMetrics cell) (cellParameters cell) (cellDensities cell)
  /-- The original scaled connection constructions over their same curvature and density parents. -/
  cellScaled : ∀ cell, Metric.Connection.Scaled (cellCurvatures cell) (cellFactors cell)
  /-- The original Green-cell parameter boxes. -/
  boxes : Fin cellCount → Box
  /-- The retained original horizontal. -/
  horizontal : Fin cellCount → Nat → Sparse Rational 2
  /-- The retained original vertical. -/
  vertical : Fin cellCount → Nat → Sparse Rational 2
  /-- The original rational Green-cell region maps. -/
  regions : Fin cellCount → RationalMap
  /-- The supplied original derivative tables of those same region maps. -/
  regionPartials : ∀ cell, RationalMap.Expressions (regions cell)
  /-- The original polynomial-boundary integral families. -/
  families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell)
  /-- The retained original area scales. -/
  areaScales : Fin cellCount → Rational
  /-- The original cached finite area programmes. -/
  areaPrograms : VectorData CachedProgram cellCount
  /-- The original four-side connection programme banks of the same cells. -/
  sidePrograms : VectorData (VectorData RefinementProgram 4) cellCount
  /-- The same mapped-curvature source bank, retaining every original Green factor. -/
  curvatureSources : Metric.Connection.Scaled.Sources cellScaled boxes horizontal vertical regions regionPartials
      families areaScales areaPrograms sidePrograms
  /-- The retained original vertex count. -/
  vertexCount : Nat
  /-- The original local cell-incidence mesh. -/
  meshCells : VectorData (IndexedQuadrilateral vertexCount) cellCount
  /-- The retained original cell word. -/
  cellWord : List (Fin cellCount)
  /-- The original retained signed area-source whole and its actual Green comparison. -/
  area : Family.SourceComparison.SumComparison curvatureSources.bank cellWord
  /-- The original four boundary curves of each retained Green cell. -/
  cellCurves : VectorData (VectorData RationalCurve 4) cellCount
  /-- The supplied original differentials of those same cell curves. -/
  cellDifferentials : Family.SourceComparison.Differentials cellCurves
  /-- The original retained cell connection output heads. -/
  cellHeads : VectorData (VectorData CoherentNamed 4) cellCount
  /-- The exact original construction equation for the retained cell head. -/
  cellHeadOriginal : ∀ cell slot, (cellHeads.get cell).get slot = ((sidePrograms.get cell).get slot).output
  /-- The original retained cell connection geometric caches. -/
  cellViews : VectorData (VectorData GeometricApproximation 4) cellCount
  /-- The exact original construction equation for the retained cell views. -/
  cellViewsOriginal : ∀ cell slot, (cellViews.get cell).get slot = ((sidePrograms.get cell).get slot).geometric
  /-- The original label type of the active boundary path. -/
  Vertex : Type
  /-- The original typed boundary-step family. -/
  Step : Vertex → Vertex → Type
  /-- The original inclusion predicate on the retained boundary labels. -/
  Included : Vertex → Prop
  /-- The retained original start. -/
  start : Vertex
  /-- The retained original vertices. -/
  vertices : List Vertex
  /-- The original ordered active boundary path. -/
  walk : Purelib.Data.List.Path Step Included start vertices
  /-- The original boundary-step to cell-side occurrence assignment. -/
  active : ∀ {first last}, Step first last → Fin cellCount × Fin 4
  /-- The same three active side occurrences in their original order. -/
  labels : Fin 3 → Fin cellCount × Fin 4
  /-- The exact original construction equation for the retained walk. -/
  walkOriginal : walk.readSteps active = List.ofFn labels
  /-- The original ordered collapsed cell-side occurrences. -/
  collapsed : List (Fin cellCount × Fin 4)
  /-- Genuine zero-velocity geometry for those same collapsed occurrences. -/
  collapsedGeometry : ∀ occurrence ∈ collapsed,
      Metric.Connection.Scaled.Sources.CollapsedGeometry (boxes := boxes) (maps := regions)
        (expressions := regionPartials) occurrence.1 occurrence.2
  /-- The original collapsed programmes admit the actual zero coefficient. -/
  collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram sidePrograms occurrence).Admits (fun _ => 0)
  /-- The original ordered internal cell-side pairs. -/
  pairs : List ((Fin cellCount × Fin 4) × (Fin cellCount × Fin 4))
  /-- The exact permutation of active, collapsed and internally paired original occurrences. -/
  incidence : List.Perm (Family.SourceComparison.occurrences meshCells cellWord)
      ((walk.readSteps active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2]))
  /-- Genuine opposite point and jet geometry of every original internal pair. -/
  seamOpposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite meshCells cellCurves cellDifferentials pair
  /-- The original physical metric of the active three-side word. -/
  metric : Metric.Field
  /-- The retained original first derivative expressions of that metric. -/
  metricPartials : Metric.Field.Expressions metric
  /-- The original connection expressions over those same metric tables. -/
  connectionExpressions : Metric.Connection.Expressions metric metricPartials
  /-- The original curvature expressions over that same connection. -/
  curvature : Metric.Curvature.Expressions connectionExpressions
  /-- The original signed determinant-density expression. -/
  density : RationalFunction 2
  /-- The original algebraic determinant factorization, without a global positivity extension. -/
  factor : DeterminantFactor.Factorization metric parameter density
  /-- The same original scaled connection and curvature construction. -/
  scaled : Metric.Connection.Scaled curvature factor
  /-- The original cell-side programmes admit the same physical connection form coefficient. -/
  cellAdmitted : ∀ cell slot, ((sidePrograms.get cell).get slot).Admits
      (RationalForm.coefficient scaled.forms ((cellCurves.get cell).get slot) ((cellDifferentials.get cell).get slot))
  /-- The actual three original physical positional curves. -/
  sideCurves : Fin 3 → RationalCurve
  /-- The retained first differentials of those same positional curves. -/
  sideData : ∀ position, (sideCurves position).Differential
  /-- The retained acceleration differentials of the original velocity-curve parents. -/
  accelerations : ∀ position, (sideData position).tangentCurve.Differential
  /-- The active cell-side and physical side have the same actual unit-interval points. -/
  cellPoint : ∀ position time, 0 ≤ time → time ≤ 1 →
      (sideCurves position).point time = ((cellCurves.get (labels position).1).get (labels position).2).point time
  /-- The active cell-side and physical side have the same actual original first jets. -/
  cellTangent : ∀ position time, 0 ≤ time → time ≤ 1 → (sideData position).tangent time =
      ((cellDifferentials.get (labels position).1).get (labels position).2).tangent time
  /-- The original physical metric evaluation points along the active sides. -/
  points : Fin 3 → Rational → Point Rational
  /-- The exact original construction equation for the retained point. -/
  pointOriginal : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (⟨((sideCurves position).point (0 + (1 - 0) * unit)).re,
        ((sideCurves position).point (0 + (1 - 0) * unit)).im⟩ : Point Rational) = points position unit
  /-- The genuine original side-curve denominator domains on the unit interval. -/
  sideDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (sideCurves position).denominatorAt (0 + (1 - 0) * unit) ≠ 0
  /-- The actual original side velocities are nonzero on the admitted interval. -/
  sideNonzero : ∀ position unit, 0 ≤ unit → unit ≤ 1 →
      (sideData position).tangent (0 + (1 - 0) * unit) ≠ 0
  /-- The original metric is admitted at each actual side point. -/
  metricDomains : ∀ position unit, 0 ≤ unit → unit ≤ 1 → metric.Admitted (points position unit)
  /-- The retained original metric differential data at those same points. -/
  pointData : ∀ position unit lower upper,
      Metric.Field.Differential metric (points position unit) (metricDomains position unit lower upper)
  /-- The retained original partials retained. -/
  partialsRetained : ∀ position unit lower upper, (pointData position unit lower upper).expressions = metricPartials
  /-- The original pointwise connections over those same metric datums. -/
  connections : ∀ position unit lower upper, Metric.Connection (pointData position unit lower upper)
  /-- The retained original connection differentials over their actual expression tables. -/
  differentials : ∀ position unit lower upper, Metric.Connection.Differential connectionExpressions
      (pointData position unit lower upper) (partialsRetained position unit lower upper)
        (connections position unit lower upper)
  /-- The genuine pointwise determinant-parameter maps along the physical sides. -/
  sideChanges : ∀ position unit lower upper,
      Pair.ParameterMap Rational (pointData position unit lower upper).form.determinant parameter
  /-- The retained original aligned metric frames at those same side points. -/
  sideFrames : ∀ position unit lower upper,
      Gram.Frame (pointData position unit lower upper).form (sideChanges position unit lower upper)
        (⟨1, 0⟩ : Point Rational)
  /-- The frame scale is the same actual signed density evaluation. -/
  sideParameter : ∀ position unit lower upper,
      (sideChanges position unit lower upper).factor = density.eval (Point.environment (points position unit))
  /-- Actual coframe-image position equations for the original physical velocities. -/
  sidePositions : ∀ position unit lower upper,
      Geodesic.Source.Framed.PositionEquation (sideData position) (targets (side position))
        (sideFrames position unit lower upper) unit
  /-- Actual coframe-image first-jet equations for the original velocities and accelerations. -/
  sideTangents : ∀ position unit lower upper,
      Geodesic.Source.Framed.TangentEquation (sideData position) (accelerations position)
        (targets (side position)) (connections position unit lower upper) (sideFrames position unit lower upper) unit
  /-- The three original intrinsic geodesic programmes. -/
  intrinsicPrograms : Fin 3 → RefinementProgram
  /-- The original intrinsic programmes admit the true metric geodesic coefficients. -/
  intrinsicAdmitted : ∀ position, (intrinsicPrograms position).Admits
      (Geodesic.curveExpression factor connectionExpressions (sideData position)
        (accelerations position) 0 1)
  /-- The complete original intrinsic programme observations. -/
  intrinsicObservations : ∀ position, (intrinsicPrograms position).Observation
  /-- The complete original active connection-programme observations. -/
  connectionObservations : ∀ position,
      (Family.SourceComparison.occurrenceProgram sidePrograms (labels position)).Observation
  /-- The retained original three-entry intrinsic observation fold. -/
  intrinsicWhole : Sum.ObservedFold (fun position => (intrinsicObservations position).output)
      (fun position => (intrinsicObservations position).geometric) [0, 1, 2]
  /-- The retained original three-entry angular observation fold. -/
  angularSides : Sum.ObservedFold (fun position => (observations (side position)).output)
      (fun position => (observations (side position)).geometric) [0, 1, 2]
  /-- The retained original three-entry active connection observation fold. -/
  connectionWhole : Sum.ObservedFold (fun position => (connectionObservations position).output)
      (fun position => (connectionObservations position).geometric) [0, 1, 2]
  /-- The retained original three-entry exterior observation fold. -/
  exteriorWhole : Sum.ObservedFold (fun position => (observations (exterior position)).output)
      (fun position => (observations (exterior position)).geometric) [0, 1, 2]
  /-- The supplied original positive-curvature head. -/
  positiveCurvature : CoherentNamed
  /-- The exact original construction equation for the retained positive. -/
  positiveOriginal : positiveCurvature = CoherentNamed.neg area.area
  /-- The same retained original physical half-unit head. -/
  half : CoherentNamed
  /-- The genuine retained twice-half comparison to the same original period. -/
  twiceHalf : NamedEquivalent (CoherentNamed.add half half).name periodView.1.name
  /-- The three original physical corner heads in vertex order. -/
  cornerHeads : Fin 3 → CoherentNamed
  /-- The original geometric caches of those same corner heads. -/
  cornerViews : Fin 3 → GeometricApproximation
  /-- The exact original construction equation for the retained corner. -/
  cornerOriginal : ∀ position, cornerHeads position =
      CoherentNamed.add half (CoherentNamed.neg (observations (exterior position)).output)
  /-- The retained original three-corner observation fold. -/
  cornerWhole : Sum.ObservedFold cornerHeads cornerViews [0, 1, 2]
  /-- The same original face-excess head. -/
  excess : CoherentNamed
  /-- The exact original construction equation for the retained excess. -/
  excessOriginal : excess = CoherentNamed.add cornerWhole.1 (CoherentNamed.neg half)

namespace PhysicalInputs

variable {parameter : Rational}

/-- Read the same retained signed area whole from its original Green comparison. -/
@[expose] def areaHead (input : PhysicalInputs parameter) : CoherentNamed := input.area.area

/-- Read the same retained positive-curvature head. -/
@[expose] def curvatureHead (input : PhysicalInputs parameter) : CoherentNamed := input.positiveCurvature

/-- Read the same intrinsic whole head from its original complete observation fold. -/
@[expose] def intrinsicHead (input : PhysicalInputs parameter) : CoherentNamed := input.intrinsicWhole.1

/-- Read one original intrinsic side output from its complete programme observation. -/
@[expose] def sideHead (input : PhysicalInputs parameter) (position : Fin 3) : CoherentNamed :=
  (input.intrinsicObservations position).output

/-- Read one original intrinsic side geometric cache from that same complete observation. -/
@[expose] def sideView (input : PhysicalInputs parameter) (position : Fin 3) : GeometricApproximation :=
  (input.intrinsicObservations position).geometric

/-- Adopt the complete original intrinsic side fold at its exact exposed head and view aliases. -/
@[expose] def sideFold (input : PhysicalInputs parameter) :
    Sum.ObservedFold input.sideHead input.sideView [0, 1, 2] := input.intrinsicWhole

/-- Read the same original physical corner head at its genuine vertex position. -/
@[expose] def cornerHead (input : PhysicalInputs parameter) (position : Fin 3) : CoherentNamed :=
  input.cornerHeads position

/-- Read the same corner whole head from its original complete observation fold. -/
@[expose] def cornerSum (input : PhysicalInputs parameter) : CoherentNamed := input.cornerWhole.1

/-- Read the original geometric cache of a physical corner at its genuine vertex position. -/
@[expose] def cornerView (input : PhysicalInputs parameter) (position : Fin 3) : GeometricApproximation :=
  input.cornerViews position

/-- Adopt the complete original corner fold at its exact exposed head and view aliases. -/
@[expose] def cornerFold (input : PhysicalInputs parameter) :
    Sum.ObservedFold input.cornerHead input.cornerView [0, 1, 2] := input.cornerWhole

/-- Read the same retained face-excess head. -/
@[expose] def excessHead (input : PhysicalInputs parameter) : CoherentNamed := input.excess

/-- Derive the actual local physical source comparison from the retained original construction inputs.

The original coefficient, Green sewing, admitted angular source and framed
geodesic operations consume the stored caches. The same curvature,
intrinsic and corner/excess heads are read without rebuilding any metric,
curve, programme, observation, filling or fold. No local balance is stored
or supplied, and intended-face physical coverage remains independent.
-/
@[noinline] def curvature_geodesic_excess (input : PhysicalInputs parameter) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name :=
  CoframeSources.curvature_geodesic_excess (parameter := parameter)
    (positive := input.positive) (form := input.form)
    (a := input.a) (b := input.b)
    (c := input.c) (axis := input.axis)
    (change := input.change) (formPositive := input.formPositive)
    (triangle := input.triangle) (referenceFrame := input.referenceFrame)
    (changePositive := input.changePositive) (curves := input.curves)
    (rays := input.rays) (raw := input.raw)
    (sideFactor := input.sideFactor) (exteriorFactor := input.exteriorFactor)
    (sidePositive := input.sidePositive) (exteriorPositive := input.exteriorPositive)
    (sideValue := input.sideValue) (exteriorValue := input.exteriorValue)
    (rawPath := input.rawPath) (matrices := input.matrices)
    (images := input.images) (targets := input.targets)
    (scans := input.scans) (bases := input.bases)
    (coframe := input.coframe) (sourceDefined := input.sourceDefined)
    (baseDefined := input.baseDefined) (matrixDefined := input.matrixDefined)
    (matrixReading := input.matrixReading) (forms := input.forms)
    (changes := input.changes) (frames := input.frames)
    (frameReading := input.frameReading) (first := input.first)
    (mixed := input.mixed) (last := input.last)
    (coefficients := input.coefficients) (lowerA := input.lowerA)
    (lowerD := input.lowerD) (ceiling := input.ceiling)
    (positiveA := input.positiveA) (positiveD := input.positiveD)
    (ceilingNonnegative := input.ceilingNonnegative) (bounds := input.bounds)
    (baseMeetings := input.baseMeetings) (rayFactors := input.rayFactors)
    (rayPositive := input.rayPositive) (rayMeetings := input.rayMeetings)
    (intervals := input.intervals) (covers := input.covers)
    (leaves := input.leaves) (physical := input.physical)
    (rawExpressions := input.rawExpressions) (floors := input.floors)
    (uppers := input.uppers) (numeratorFactors := input.numeratorFactors)
    (banks := input.banks) (chords := input.chords)
    (coverScans := input.coverScans) (coverIntervals := input.coverIntervals)
    (coverOriginal := input.coverOriginal) (rootPartials := input.rootPartials)
    (rootPartialsOriginal := input.rootPartialsOriginal) (rawOriginal := input.rawOriginal)
    (programs := input.programs) (admitted := input.admitted)
    (observations := input.observations) (leafObservations := input.leafObservations)
    (chordPrograms := input.chordPrograms) (chordAdmitted := input.chordAdmitted)
    (chordObservations := input.chordObservations) (partials := input.partials)
    (partialsOriginal := input.partialsOriginal) (pivots := input.pivots)
    (transverses := input.transverses) (pivotDerivatives := input.pivotDerivatives)
    (transverseDerivatives := input.transverseDerivatives) (pivotsOriginal := input.pivotsOriginal)
    (transversesOriginal := input.transversesOriginal) (pivotDerivativesOriginal := input.pivotDerivativesOriginal)
    (transverseDerivativesOriginal := input.transverseDerivativesOriginal) (values := input.values)
    (radii := input.radii) (factors := input.factors)
    (radiiOriginal := input.radiiOriginal) (factorsOriginal := input.factorsOriginal)
    (common := input.common) (commonAdmitted := input.commonAdmitted)
    (positions := input.positions) (positionsOriginal := input.positionsOriginal)
    (leafFolds := input.leafFolds) (chordFolds := input.chordFolds)
    (reciprocal := input.reciprocal) (reciprocalOriginal := input.reciprocalOriginal)
    (normalized := input.normalized) (occurrences := input.occurrences)
    (inventory := input.inventory) (normalizedOriginal := input.normalizedOriginal)
    (leafWords := input.leafWords) (leafWordsOriginal := input.leafWordsOriginal)
    (parts := input.parts) (radial := input.radial)
    (tables := input.tables) (cellPrograms := input.cellPrograms)
    (cellProgramsOriginal := input.cellProgramsOriginal) (cellObservations := input.cellObservations)
    (rowWords := input.rowWords) (rowWordsOriginal := input.rowWordsOriginal)
    (rowFolds := input.rowFolds) (cells := input.cells)
    (cellsOriginal := input.cellsOriginal) (cellFolds := input.cellFolds)
    (canonical := input.canonical) (periodProgram := input.periodProgram)
    (periodOriginal := input.periodOriginal) (periodView := input.periodView)
    (periodOutput := input.periodOutput) (periodGeometric := input.periodGeometric)
    (initials := input.initials) (terminals := input.terminals)
    (initialCompared := input.initialCompared) (terminalCompared := input.terminalCompared)
    (periodCompared := input.periodCompared) (whole := input.whole)
    (cellCount := input.cellCount) (cellMetrics := input.cellMetrics)
    (cellPartials := input.cellPartials) (cellConnections := input.cellConnections)
    (cellCurvatures := input.cellCurvatures) (cellParameters := input.cellParameters)
    (cellDensities := input.cellDensities) (cellFactors := input.cellFactors)
    (cellScaled := input.cellScaled) (boxes := input.boxes)
    (horizontal := input.horizontal) (vertical := input.vertical)
    (regions := input.regions) (regionPartials := input.regionPartials)
    (families := input.families) (areaScales := input.areaScales)
    (areaPrograms := input.areaPrograms) (sidePrograms := input.sidePrograms)
    (curvatureSources := input.curvatureSources) (vertexCount := input.vertexCount)
    (meshCells := input.meshCells) (cellWord := input.cellWord)
    (area := input.area) (cellCurves := input.cellCurves)
    (cellDifferentials := input.cellDifferentials) (cellHeads := input.cellHeads)
    (cellHeadOriginal := input.cellHeadOriginal) (cellViews := input.cellViews)
    (cellViewsOriginal := input.cellViewsOriginal) (Vertex := input.Vertex)
    (Step := input.Step) (Included := input.Included)
    (start := input.start) (vertices := input.vertices)
    (walk := input.walk) (active := input.active)
    (labels := input.labels) (walkOriginal := input.walkOriginal)
    (collapsed := input.collapsed) (collapsedGeometry := input.collapsedGeometry)
    (collapsedAdmitted := input.collapsedAdmitted) (pairs := input.pairs)
    (incidence := input.incidence) (seamOpposite := input.seamOpposite)
    (metric := input.metric) (metricPartials := input.metricPartials)
    (connectionExpressions := input.connectionExpressions) (curvature := input.curvature)
    (density := input.density) (factor := input.factor)
    (scaled := input.scaled) (cellAdmitted := input.cellAdmitted)
    (sideCurves := input.sideCurves) (sideData := input.sideData)
    (accelerations := input.accelerations) (cellPoint := input.cellPoint)
    (cellTangent := input.cellTangent) (points := input.points)
    (pointOriginal := input.pointOriginal) (sideDomains := input.sideDomains)
    (sideNonzero := input.sideNonzero) (metricDomains := input.metricDomains)
    (pointData := input.pointData) (partialsRetained := input.partialsRetained)
    (connections := input.connections) (differentials := input.differentials)
    (sideChanges := input.sideChanges) (sideFrames := input.sideFrames)
    (sideParameter := input.sideParameter) (sidePositions := input.sidePositions)
    (sideTangents := input.sideTangents) (intrinsicPrograms := input.intrinsicPrograms)
    (intrinsicAdmitted := input.intrinsicAdmitted) (intrinsicObservations := input.intrinsicObservations)
    (connectionObservations := input.connectionObservations) (intrinsicWhole := input.intrinsicWhole)
    (angularSides := input.angularSides) (connectionWhole := input.connectionWhole)
    (exteriorWhole := input.exteriorWhole) (positiveCurvature := input.positiveCurvature)
    (positiveOriginal := input.positiveOriginal) (half := input.half)
    (twiceHalf := input.twiceHalf) (cornerHeads := input.cornerHeads)
    (cornerViews := input.cornerViews) (cornerOriginal := input.cornerOriginal)
    (cornerWhole := input.cornerWhole) (excess := input.excess)
    (excessOriginal := input.excessOriginal)

/-- Derive one original angular programme's open reading from its retained source, chord and radial-cell data.

The original complete observation, endpoint observations, canonical period
and independently scanned crossing count remain operands. Actual denominator
exclusion and the original finite source admissions derive this local
reading; no endpoint-source or period comparison for the programme is input.
-/
@[noinline] def piece_reading (input : PhysicalInputs parameter) (index : Fin 6) :
    Endpoint.Reading (input.observations index).output (input.initials index).fold.1
      (input.terminals index).fold.1 input.periodView.1 (input.scans index).traversal.crossings := by
  have domain (time : Rational) (inside : (input.scans index).interval.Contains time) :
      (input.images index).2.1.curve.denominatorAt time ≠ 0 := by
    have ends := target_bounds input.curves input.rays input.matrices input.images input.targets input.scans index
    let held : UnitTime := ⟨time, by
      change (input.scans index).interval.lower ≤ time ∧ time ≤ (input.scans index).interval.upper at inside
      rewrite [ends.1, ends.2] at inside
      exact inside⟩
    exact (input.images index).defined time (input.sourceDefined index held) (input.matrixDefined index held)
  exact (input.chords index).admitted_reading_ofObservations input.positive (input.coverScans index)
    (input.coverIntervals index) (input.coverOriginal index) (input.scans index) domain
    (by decide : (0 : Rational) < 1) (input.rootPartials index) (input.rootPartialsOriginal index)
    (input.rawOriginal index) (input.programs index) (input.admitted index) (input.observations index)
    (input.leafObservations index) (input.chordPrograms index) (input.chordAdmitted index)
    (input.chordObservations index) (input.partials index) (input.partialsOriginal index) (input.pivots index)
    (input.transverses index) (input.pivotDerivatives index) (input.transverseDerivatives index)
    (input.pivotsOriginal index) (input.transversesOriginal index) (input.pivotDerivativesOriginal index)
    (input.transverseDerivativesOriginal index) (input.values index) (input.radii index) (input.factors index)
    (input.radiiOriginal index) (input.factorsOriginal index) (input.common index) (input.commonAdmitted index)
    (input.positions index) (input.positionsOriginal index) (input.leafFolds index) (input.chordFolds index)
    input.reciprocal input.reciprocalOriginal (input.normalized index) (input.occurrences index)
    (input.inventory index) (input.normalizedOriginal index) (input.leafWords index) (input.leafWordsOriginal index)
    (input.parts index) (input.radial index) (input.tables index) (input.cellPrograms index)
    (input.cellProgramsOriginal index) (input.cellObservations index) (input.rowWords index)
    (input.rowWordsOriginal index) (input.rowFolds index) (input.cells index) (input.cellsOriginal index)
    (input.cellFolds index) input.canonical input.periodProgram input.periodOriginal input.periodView
    input.periodOutput input.periodGeometric (input.initials index) (input.terminals index)
    (input.initialCompared index) (input.terminalCompared index) input.periodCompared

end PhysicalInputs

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources renaming SameChartArea → SourceArea

variable {parameter : Rational}

/-- The original face's same-chart area view is indexed by its same original source bank and scaled cache. -/
abbrev SameChartArea (input : PhysicalInputs parameter) :=
  Scaled.Sources.SameChartArea input.curvatureSources input.scaled

namespace SameChartArea

/-- Construct the original face-specialized area view from the same supplied fields. -/
abbrev mk {input : PhysicalInputs parameter}
    (parameters : ∀ cell, input.cellParameters cell = parameter)
    (xx : ∀ cell, (input.cellMetrics cell).xx.Identity input.metric.xx)
    (xy : ∀ cell, (input.cellMetrics cell).xy.Identity input.metric.xy)
    (yy : ∀ cell, (input.cellMetrics cell).yy.Identity input.metric.yy)
    (regionDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.regions cell).Defined ⟨point.re, point.im⟩)
    (cellAdmitted : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.cellMetrics cell).Admitted ((input.regions cell).eval ⟨point.re, point.im⟩))
    (faceAdmitted : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      input.metric.Admitted ((input.regions cell).eval ⟨point.re, point.im⟩))
    (cellValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Metric.Curvature.Values (input.cellConnections cell) ((input.regions cell).eval ⟨point.re, point.im⟩)
        (cellAdmitted cell point inside))
    (faceValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Metric.Curvature.Values input.connectionExpressions ((input.regions cell).eval ⟨point.re, point.im⟩)
        (faceAdmitted cell point inside))
    (cellDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.cellDensities cell).Defined (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (faceDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      input.density.Defined (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (cellPositive : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      0 < (input.cellDensities cell).eval (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (facePositive : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      0 < input.density.eval (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    : SameChartArea input :=
  ⟨parameters, xx, xy, yy, regionDefined, cellAdmitted, faceAdmitted, cellValues, faceValues, cellDefined,
    faceDefined, cellPositive, facePositive⟩

/-- Read the original face-specialized parameters from the same retained area view. -/
abbrev parameters {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.parameters view

/-- Read the original face-specialized xx from the same retained area view. -/
abbrev xx {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.xx view

/-- Read the original face-specialized xy from the same retained area view. -/
abbrev xy {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.xy view

/-- Read the original face-specialized yy from the same retained area view. -/
abbrev yy {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.yy view

/-- Read the original face-specialized regionDefined from the same retained area view. -/
abbrev regionDefined {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.regionDefined view

/-- Read the original face-specialized cellAdmitted from the same retained area view. -/
abbrev cellAdmitted {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.cellAdmitted view

/-- Read the original face-specialized faceAdmitted from the same retained area view. -/
abbrev faceAdmitted {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.faceAdmitted view

/-- Read the original face-specialized cellValues from the same retained area view. -/
abbrev cellValues {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.cellValues view

/-- Read the original face-specialized faceValues from the same retained area view. -/
abbrev faceValues {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.faceValues view

/-- Read the original face-specialized cellDefined from the same retained area view. -/
abbrev cellDefined {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.cellDefined view

/-- Read the original face-specialized faceDefined from the same retained area view. -/
abbrev faceDefined {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.faceDefined view

/-- Read the original face-specialized cellPositive from the same retained area view. -/
abbrev cellPositive {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.cellPositive view

/-- Read the original face-specialized facePositive from the same retained area view. -/
abbrev facePositive {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.facePositive view

/-- Read the original face-specialized factorAt from the same retained area view. -/
abbrev factorAt {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.factorAt view

/-- Read the original face-specialized scaledAt from the same retained area view. -/
abbrev scaledAt {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.scaledAt view

/-- Read the original face-specialized scaledAt_original from the same retained area view. -/
abbrev scaledAt_original {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.scaledAt_original view

/-- Read the original face-specialized curvature_original from the same retained area view. -/
abbrev curvature_original {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.curvature_original view

/-- Read the original face-specialized sources from the same retained area view. -/
abbrev sources {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.sources view

/-- Read the original face-specialized sources_bank from the same retained area view. -/
abbrev sources_bank {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.sources_bank view

/-- Read the original face-specialized integrates_ofSources from the same retained area view. -/
abbrev integrates_ofSources {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.integrates_ofSources view

/-- Read the original face-specialized integrates from the same retained area view. -/
abbrev integrates {input : PhysicalInputs parameter} (view : SameChartArea input) :=
  SourceArea.integrates view

end SameChartArea

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Periods

variable {parameter : Rational}

/-- Original face angular caches derive a genuine vertex exterior Reading at its retained turn-observation anchors.

The canonical source equality is an identity of the configured complete
original bank, not a comparison of unrelated outputs. Its actual factory
readbacks identify both retained period pairs. Independent original face
and turn prefixes keep their own preparations and chronological caches;
actual endpoint-to-geometry controllers compare them through the same
canonical primitive. The original programme observation and independently
scanned cut count are unchanged, and no programme Reading is supplied.
-/
@[noinline] def exterior_reading_ofComparisons (input : PhysicalInputs parameter) (position : Fin 3)
    {canonical : Diamond.Source parameter} (canonicalOriginal : canonical = input.canonical)
    {word : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison word canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical
      (Lifted.positiveTurn canonical.positive (input.scans (exterior position)).traversal.initial.direction)
      comparison outputs period denominator)
    (product : TurnObservation canonical
      (Lifted.compose
        (Lifted.positiveTurn canonical.positive (input.scans (exterior position)).traversal.initial.direction)
        (input.scans (exterior position)).traversal.turn) comparison outputs period denominator)
    (firstCompared : NamedEquivalent first.endpoint.1.name (PeriodMatrix.geometricNamed first.endpoint.2).name)
    (productCompared : NamedEquivalent product.endpoint.1.name (PeriodMatrix.geometricNamed product.endpoint.2).name) :
    Endpoint.Reading (input.observations (exterior position)).output first.endpoint.1 product.endpoint.1 period.1
      (input.scans (exterior position)).traversal.crossings := by
  cases canonicalOriginal
  have samePeriod : period = input.periodView := Prod.ext
    ((first.period_output_eq.trans comparison.target_eq).trans input.periodOutput.symm)
    (first.period_geometric_eq.trans input.periodGeometric.symm)
  cases samePeriod
  let initial := first.endpointObservation
  let terminal := product.endpointObservation
  have initialFold := (TurnObservation.endpointObservation_readback first).2.2.2
  have terminalFold := (TurnObservation.endpointObservation_readback product).2.2.2
  have initialGeometry : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) initialFold) firstCompared
  have terminalGeometry : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) terminalFold) productCompared
  have endpoint : (Lifted.compose
      (Lifted.positiveTurn input.canonical.positive
        (input.scans (exterior position)).traversal.initial.direction)
      (input.scans (exterior position)).traversal.turn).direction =
        (input.scans (exterior position)).traversal.terminal.direction := by
    have actual := congrArg Lifted.direction (input.scans (exterior position)).traversal.initial_compose_turn
    change (Lifted.compose (Lifted.positiveTurn input.canonical.positive
      (input.scans (exterior position)).traversal.initial.direction)
      (input.scans (exterior position)).traversal.turn).direction =
        Direction.multiply (input.scans (exterior position)).traversal.positive
          (input.scans (exterior position)).traversal.terminal.direction Direction.one at actual
    exact actual.trans (Direction.multiply_one (input.scans (exterior position)).traversal.positive _)
  have before := Endpoint.Observation.equivalent_ofComparisons input.canonical input.periodProgram
    input.periodOriginal input.periodView input.periodGeometric _ _ rfl
    (input.initials (exterior position)) initial (input.initialCompared (exterior position)) initialGeometry
  have after := Endpoint.Observation.equivalent_ofComparisons input.canonical input.periodProgram
    input.periodOriginal input.periodView input.periodGeometric _ _ endpoint.symm
    (input.terminals (exterior position)) terminal (input.terminalCompared (exterior position)) terminalGeometry
  have initialCompared : NamedEquivalent (input.initials (exterior position)).fold.1.name first.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent (input.initials (exterior position)).fold.1.name retained.1.name) initialFold) before
  have terminalCompared : NamedEquivalent (input.terminals (exterior position)).fold.1.name product.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent (input.terminals (exterior position)).fold.1.name retained.1.name) terminalFold) after
  exact Endpoint.Reading.reanchor (input.observations (exterior position)).output
    (input.initials (exterior position)).fold.1 (input.terminals (exterior position)).fold.1
    first.endpoint.1 product.endpoint.1 input.periodView.1 (input.scans (exterior position)).traversal.crossings
    (input.piece_reading (exterior position)) initialCompared terminalCompared

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

end
