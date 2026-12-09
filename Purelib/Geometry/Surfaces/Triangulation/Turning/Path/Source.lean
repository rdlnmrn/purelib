module

import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Data.List.Permutation
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
import Purelib.RationalFunctions.Curve.Turning.Frame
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
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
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
  (targets : ∀ index, Prepared (images index).horizontal.curve 0 1)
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
    Endpoint.Reading whole.value (initials 0).fold.1 (terminals 5).fold.1 periodView.1 1 := by
  have domain (index : Fin 6) (time : Rational) (inside : (scans index).interval.Contains time) :
      (images index).horizontal.curve.denominatorAt time ≠ 0 := by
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
    whole.value whole.value_eq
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
  exact Eq.mp (congrArg (fun count : Int => Endpoint.Reading whole.value (initials 0).fold.1
    (terminals 5).fold.1 periodView.1 count) actual) retained

/-- Genuine six-piece angular and exterior source observations give the same retained canonical period.

The original triangle and positive coframe geometry independently derive
one full lift, count one and raw normalization four. The actual admitted
programmes derive their open readings; paid endpoint comparisons close
the same original word before the common anchor cancels. No source-period
comparison, per-entry reading or prescribed winding is a premise.
-/
@[noinline] def admitted_period : NamedEquivalent whole.value.name periodView.1.name := by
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
  let retained := Endpoint.Reading.reanchor whole.value (initials 0).fold.1 (terminals 5).fold.1
    (initials 0).fold.1 (initials 0).fold.1 periodView.1 1 reading (NamedEquivalent.refl _) closed
  change NamedEquivalent whole.value.name (CoherentNamed.add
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
  (excess : CoherentNamed) (excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg half))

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
    NamedEquivalent excess.name (CoherentNamed.add positiveCurvature intrinsicWhole.value).name := by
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
  have sourceOriginal : connectionWhole.value = RefinementProgram.outputSum
      ((walk.readSteps active).map (Family.SourceComparison.occurrenceProgram sidePrograms)) := by
    rewrite [walkOriginal, Purelib.Data.List.OfFn.Basic.map_ofFn]
    exact connectionOriginal
  let stokes := curvatureSources.sewn_path_ofObservations meshCells area scaled.forms cellCurves cellDifferentials
    cellAdmitted cellHeads cellHeadOriginal cellViews cellViewsOriginal walk active collapsed collapsedGeometry
    collapsedAdmitted pairs incidence seamOpposite connectionWhole.value sourceOriginal
  have imageDomains (position : Fin 3) (unit : Rational) (lower : 0 ≤ unit) (upper : unit ≤ 1) :
      (images (side position)).horizontal.curve.denominatorAt (0 + (1 - 0) * unit) ≠ 0 := by
    have timeOriginal : (0 + (1 - 0) * unit : Rational) = unit := by ring1
    rewrite [timeOriginal]
    exact (images (side position)).defined unit (sourceDefined (side position) ⟨unit, lower, upper⟩)
      (matrixDefined (side position) ⟨unit, lower, upper⟩)
  let boundary := Geodesic.Source.Framed.sum (fun _ : Fin 3 => metric)
    (fun _ => metricPartials) (fun _ => connectionExpressions) (fun _ => curvature) (fun _ => density)
    (fun _ => factor) sideCurves (fun position => (images (side position)).horizontal.curve) sideData accelerations
    (fun _ => 0) (fun _ => 1) (fun position => targets (side position)) points pointOriginal sideDomains
    imageDomains sideNonzero metricDomains pointData partialsRetained connections differentials sideChanges
    sideFrames sideParameter sidePositions sideTangents (fun _ => scaled) intrinsicPrograms
    (fun position => programs (side position)) connectionPrograms intrinsicAdmitted
    (fun position => admitted (side position)) connectionAdmitted intrinsicObservations
    (fun position => observations (side position)) connectionObservations [0, 1, 2]
    intrinsicWhole.value angularSides.value connectionWhole.value intrinsicOriginal angularOriginal connectionOriginal
  have addition : NamedEquivalent intrinsicWhole.value.name
      (CoherentNamed.add angularSides.value connectionWhole.value).name :=
    Eq.mp (congrArg₂ (fun first last : CoherentNamed => NamedEquivalent first.name last.name)
      boundary.property.1 (congrArg₂ CoherentNamed.add boundary.property.2.1 boundary.property.2.2))
        boundary.val.equivalent
  have zero : NamedEquivalent (CoherentNamed.add positiveCurvature connectionWhole.value).name
      (CoherentNamed.Coherence.exact 0).name := by
    have negative := Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent positiveCurvature.name head.name) (NamedEquivalent.refl _) positiveOriginal
    exact (Congruence.coherentAdd_respects positiveCurvature (CoherentNamed.neg area.area)
      connectionWhole.value area.area negative stokes.symm).trans (Neg.coherentAdd_neg_left area.area)
  let physicalAngular :=
    (Congruence.coherentAdd_respects positiveCurvature positiveCurvature intrinsicWhole.value
      (CoherentNamed.add angularSides.value connectionWhole.value) (NamedEquivalent.refl _) addition).trans
      ((Congruence.coherentAdd_respects positiveCurvature positiveCurvature
        (CoherentNamed.add angularSides.value connectionWhole.value)
        (CoherentNamed.add connectionWhole.value angularSides.value)
        (NamedEquivalent.refl _) (Add.coherentAdd_comm angularSides.value connectionWhole.value)).trans
        ((Add.coherentAdd_assoc positiveCurvature connectionWhole.value angularSides.value).symm.trans
          ((Congruence.coherentAdd_respects (CoherentNamed.add positiveCurvature connectionWhole.value)
            (CoherentNamed.Coherence.exact 0) angularSides.value angularSides.value zero
            (NamedEquivalent.refl _)).trans
              (Add.coherentAdd_zero_left angularSides.value))))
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
  let reordered := Sum.reordering_ofComparisons heads views permutation whole.value grouped whole.geometric groupedView
    whole.value_eq rfl whole.geometric_eq rfl whole.relation groupedCompared
  let split := Sum.append_ofObservations heads [0, 2, 4] [5, 1, 3] angularSides.value exteriorWhole.value grouped
    angularSides.value_eq exteriorWhole.value_eq rfl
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
    (CoherentNamed.add positiveCurvature intrinsicWhole.value) angularSides.value exteriorWhole.value
    exteriorWhole.value physicalAngular (NamedEquivalent.refl _)).trans ((reordered.trans split).symm.trans period)
  have ordered : NamedEquivalent (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
      (fun position => (observations (exterior position)).output))).name exteriorWhole.value.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => NamedEquivalent
      (Sum.sumList (([0, 1, 2] : List (Fin 3)).map
        (fun position => (observations (exterior position)).output))).name head.name)
      exteriorWhole.value_eq) (NamedEquivalent.refl _)
  exact Geodesic.Source.excess_of_period
    (CoherentNamed.add positiveCurvature intrinsicWhole.value) exteriorWhole.value half periodView.1
    twiceHalf geometric (fun position => (observations (exterior position)).output)
    cornerHeads ordered cornerOriginal cornerWhole.value cornerWhole.value_eq excess excessOriginal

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
/-- Original physical metric, connection, curvature and scaled density factorization for a face. -/
structure PhysicalMetric (parameter : Rational) where
  /-- The original physical metric field. -/
  metric : Metric.Field
  /-- The retained original first derivative expressions of that metric. -/
  partials : Metric.Field.Expressions metric
  /-- The original connection expressions over those same metric tables. -/
  connection : Metric.Connection.Expressions metric partials
  /-- The original curvature expressions over that same connection. -/
  curvature : Metric.Curvature.Expressions connection
  /-- The original signed determinant-density expression. -/
  density : RationalFunction 2
  /-- The original algebraic determinant factorization, without a global positivity extension. -/
  factor : DeterminantFactor.Factorization metric parameter density
  /-- The same original scaled connection and curvature construction. -/
  scaled : Scaled curvature factor

set_option genInjectivity false in
/-- Retained native metric, connection, curvature and scaled density factorization for one Green cell. -/
structure GreenCellMetric where
  /-- The original metric field of the cell. -/
  metric : Metric.Field
  /-- The retained original metric derivative expressions. -/
  partials : Metric.Field.Expressions metric
  /-- The retained original connection expressions. -/
  connection : Metric.Connection.Expressions metric partials
  /-- The retained original curvature expressions. -/
  curvature : Metric.Curvature.Expressions connection
  /-- The original quadratic parameter of the cell. -/
  parameter : Rational
  /-- The original determinant-density expression of the cell. -/
  density : RationalFunction 2
  /-- The original algebraic determinant factorization of the cell. -/
  factor : DeterminantFactor.Factorization metric parameter density
  /-- The original scaled connection construction over those same curvature and density parents. -/
  scaled : Scaled curvature factor

set_option genInjectivity false in
/-- Retained parameter box, polynomial boundary family, region map and area scale for one Green cell. -/
structure GreenCellGeometry where
  /-- The original Green-cell parameter box. -/
  box : Box
  /-- The retained original horizontal polynomial boundary family. -/
  horizontal : Nat → Sparse Rational 2
  /-- The retained original vertical polynomial boundary family. -/
  vertical : Nat → Sparse Rational 2
  /-- The original rational Green-cell region map. -/
  region : RationalMap
  /-- The supplied original derivative table of that same region map. -/
  regionPartials : RationalMap.Expressions region
  /-- The original polynomial-boundary integral family. -/
  family : Family (box := box) horizontal vertical
  /-- The retained original area residual scale. -/
  areaScale : Rational

set_option genInjectivity false in
/-- Retained per-cell metric and geometry owners for one Green cell. -/
structure GreenCell where
  /-- The native metric, curvature and scaled density chain of this cell. -/
  metric : GreenCellMetric
  /-- The parameter box, polynomial boundary family, region map and area scale of this cell. -/
  geometry : GreenCellGeometry

set_option genInjectivity false in
/-- Retained cached area programmes, four-side connection programmes and mapped-curvature source bank. -/
structure GreenCellSources (cellCount : Nat) (cells : Fin cellCount → GreenCell) where
  /-- The original cached finite area programmes. -/
  areaPrograms : VectorData CachedProgram cellCount
  /-- The original four-side connection programme banks of the same cells. -/
  sidePrograms : VectorData (VectorData RefinementProgram 4) cellCount
  /-- The same mapped-curvature source bank, retaining every original Green factor. -/
  curvatureSources : Scaled.Sources
      (fun cell => (cells cell).metric.scaled)
      (fun cell => (cells cell).geometry.box)
      (fun cell => (cells cell).geometry.horizontal)
      (fun cell => (cells cell).geometry.vertical)
      (fun cell => (cells cell).geometry.region)
      (fun cell => (cells cell).geometry.regionPartials)
      (fun cell => (cells cell).geometry.family)
      (fun cell => (cells cell).geometry.areaScale)
      areaPrograms sidePrograms

set_option genInjectivity false in
/-- Retained local cell-incidence mesh, signed area comparison and cell-side curve and observation banks. -/
structure GreenMesh {cellCount : Nat} {cells : Fin cellCount → GreenCell}
    (sources : GreenCellSources cellCount cells) where
  /-- The retained original vertex count. -/
  vertexCount : Nat
  /-- The original local cell-incidence mesh. -/
  meshCells : VectorData (IndexedQuadrilateral vertexCount) cellCount
  /-- The retained original cell word. -/
  cellWord : List (Fin cellCount)
  /-- The original retained signed area-source whole and its actual Green comparison. -/
  area : Family.SourceComparison.SumComparison sources.curvatureSources.bank cellWord
  /-- The original four boundary curves of each retained Green cell. -/
  cellCurves : VectorData (VectorData RationalCurve 4) cellCount
  /-- The supplied original differentials of those same cell curves. -/
  cellDifferentials : Family.SourceComparison.Differentials cellCurves
  /-- The original retained cell connection output heads. -/
  cellHeads : VectorData (VectorData CoherentNamed 4) cellCount
  /-- The exact original construction equation for the retained cell head. -/
  cellHeadOriginal : ∀ cell slot,
      (cellHeads.get cell).get slot = ((sources.sidePrograms.get cell).get slot).output
  /-- The original retained cell connection geometric caches. -/
  cellViews : VectorData (VectorData GeometricApproximation 4) cellCount
  /-- The exact original construction equation for the retained cell views. -/
  cellViewsOriginal : ∀ cell slot,
      (cellViews.get cell).get slot = ((sources.sidePrograms.get cell).get slot).geometric

set_option genInjectivity false in
/-- Retained active boundary path and step-to-cell-side occurrence assignment. -/
structure BoundaryWalk (cellCount : Nat) where
  /-- The original label type of the active boundary path. -/
  Vertex : Type
  /-- The original typed boundary-step family. -/
  Step : Vertex → Vertex → Type
  /-- The original inclusion predicate on the retained boundary labels. -/
  Included : Vertex → Prop
  /-- The retained original start vertex. -/
  start : Vertex
  /-- The retained original vertices along the boundary walk. -/
  vertices : List Vertex
  /-- The original ordered active boundary path. -/
  walk : Purelib.Data.List.Path Step Included start vertices
  /-- The original boundary-step to cell-side occurrence assignment. -/
  active : ∀ {first last}, Step first last → Fin cellCount × Fin 4

set_option genInjectivity false in
/-- Retained collapsed occurrences, internal seam pairs, whole-mesh incidence and opposite-jet data. -/
structure MeshIncidence {cellCount : Nat} {cells : Fin cellCount → GreenCell}
    {sources : GreenCellSources cellCount cells} (mesh : GreenMesh sources)
    (walk : BoundaryWalk cellCount) where
  /-- The original ordered collapsed cell-side occurrences. -/
  collapsed : List (Fin cellCount × Fin 4)
  /-- Genuine zero-velocity geometry for those same collapsed occurrences. -/
  collapsedGeometry : ∀ occurrence ∈ collapsed,
      Scaled.Sources.CollapsedGeometry
        (boxes := fun cell => (cells cell).geometry.box)
        (maps := fun cell => (cells cell).geometry.region)
        (expressions := fun cell => (cells cell).geometry.regionPartials)
        occurrence.1 occurrence.2
  /-- The original collapsed programmes admit the actual zero coefficient. -/
  collapsedAdmitted : ∀ occurrence ∈ collapsed,
      (Family.SourceComparison.occurrenceProgram sources.sidePrograms occurrence).Admits (fun _ => 0)
  /-- The original ordered internal cell-side pairs. -/
  pairs : List ((Fin cellCount × Fin 4) × (Fin cellCount × Fin 4))
  /-- The exact permutation of active, collapsed and internally paired original occurrences. -/
  incidence : List.Perm (Family.SourceComparison.occurrences mesh.meshCells mesh.cellWord)
      ((walk.walk.readSteps walk.active ++ collapsed) ++ pairs.flatMap (fun pair => [pair.1, pair.2]))
  /-- Genuine opposite point and jet geometry of every original internal pair. -/
  seamOpposite : ∀ pair ∈ pairs,
      Family.SourceComparison.Opposite mesh.meshCells mesh.cellCurves mesh.cellDifferentials pair

set_option genInjectivity false in
/-- Retained local mapped Green filling with its cells, source bank, mesh, boundary walk and incidence. -/
structure GreenFilling where
  /-- The original finite number of Green cells in this local filling. -/
  cellCount : Nat
  /-- The per-cell native metric and geometry owners. -/
  cells : Fin cellCount → GreenCell
  /-- The cached area programmes, side programmes and mapped-curvature source bank. -/
  sources : GreenCellSources cellCount cells
  /-- The local cell-incidence mesh, area comparison and cell-side curve and observation caches. -/
  mesh : GreenMesh sources
  /-- The active boundary walk and step-to-cell-side assignment. -/
  walk : BoundaryWalk cellCount
  /-- The collapsed occurrences, internal seam pairs and whole-mesh incidence permutation. -/
  incidence : MeshIncidence mesh walk

set_option genInjectivity false in
/-- Retained pointwise metric, connection and differential data at one unit-interval side point. -/
structure SidePointMetric {parameter : Rational} (physicalMetric : PhysicalMetric parameter)
    (curve : RationalCurve) (data : curve.Differential) (point : Point Rational) (unit : Rational) where
  /-- The exact original construction equation for the retained evaluation point. -/
  pointOriginal : (⟨(curve.point (0 + (1 - 0) * unit)).re,
      (curve.point (0 + (1 - 0) * unit)).im⟩ : Point Rational) = point
  /-- The genuine original side-curve denominator domain at this unit point. -/
  domain : curve.denominatorAt (0 + (1 - 0) * unit) ≠ 0
  /-- The actual original side velocity is nonzero at this unit point. -/
  nonzero : data.tangent (0 + (1 - 0) * unit) ≠ 0
  /-- The original metric is admitted at this actual side point. -/
  metricDomain : physicalMetric.metric.Admitted point
  /-- The retained original metric differential datum at this same point. -/
  pointData : Metric.Field.Differential physicalMetric.metric point metricDomain
  /-- The retained original metric derivative expressions coincide with the face expressions. -/
  partialsRetained : pointData.expressions = physicalMetric.partials
  /-- The original pointwise connection over that same metric datum. -/
  connection : Metric.Connection pointData
  /-- The retained original connection differential over the face expression tables. -/
  differential : Metric.Connection.Differential physicalMetric.connection pointData
      partialsRetained connection

set_option genInjectivity false in
/-- Retained pointwise determinant parameter map, aligned frame and geodesic jet equations. -/
structure SidePointFrame {parameter : Rational} {physicalMetric : PhysicalMetric parameter}
    {curve : RationalCurve} {data : curve.Differential} (acceleration : data.tangentCurve.Differential)
    {targetCurve : RationalCurve} (target : Prepared targetCurve 0 1) {point : Point Rational}
    {unit : Rational} (metricData : SidePointMetric physicalMetric curve data point unit) where
  /-- The genuine pointwise determinant-parameter map at this side point. -/
  change : Pair.ParameterMap Rational metricData.pointData.form.determinant parameter
  /-- The retained original aligned metric frame at this same side point. -/
  frame : Gram.Frame metricData.pointData.form change (⟨1, 0⟩ : Point Rational)
  /-- The frame scale is the same actual signed density evaluation. -/
  parameterEq : change.factor = physicalMetric.density.eval (Point.environment point)
  /-- Actual coframe-image position equation for the original physical velocity. -/
  positionEq : Geodesic.Source.Framed.PositionEquation data target frame unit
  /-- Actual coframe-image first-jet equation for the original velocity and acceleration. -/
  tangentEq : Geodesic.Source.Framed.TangentEquation data acceleration target
      metricData.connection frame unit

set_option genInjectivity false in
/-- Retained pointwise metric, connection, frame and geodesic-jet data at one unit-interval side point. -/
structure SidePointData {parameter : Rational} (physicalMetric : PhysicalMetric parameter)
    (curve : RationalCurve) (data : curve.Differential) (acceleration : data.tangentCurve.Differential)
    {targetCurve : RationalCurve} (target : Prepared targetCurve 0 1)
    (point : Point Rational) (unit : Rational) where
  /-- The pointwise metric, connection and differential bundle at this side point. -/
  metric : SidePointMetric physicalMetric curve data point unit
  /-- The pointwise aligned frame and framed geodesic jet equations at this side point. -/
  frame : SidePointFrame acceleration target metric

set_option genInjectivity false in
/-- Retained physical curve, jets, pointwise metric/frame data and intrinsic geodesic programme for one side. -/
structure ActiveSide {parameter : Rational} (physicalMetric : PhysicalMetric parameter)
    {targetCurve : RationalCurve} (target : Prepared targetCurve 0 1) where
  /-- The actual original physical positional curve. -/
  curve : RationalCurve
  /-- The retained first differential of that same positional curve. -/
  data : curve.Differential
  /-- The retained acceleration differential of the original velocity-curve parent. -/
  acceleration : data.tangentCurve.Differential
  /-- The original physical metric evaluation point map along this active side. -/
  point : Rational → Point Rational
  /-- The retained pointwise metric, connection, frame and jet bundle along the unit interval. -/
  pointAt : ∀ unit, 0 ≤ unit → unit ≤ 1 →
      SidePointData physicalMetric curve data acceleration target (point unit) unit
  /-- The original intrinsic geodesic programme for this active side. -/
  intrinsicProgram : RefinementProgram
  /-- The original intrinsic programme admits the true metric geodesic coefficient. -/
  intrinsicAdmitted : intrinsicProgram.Admits
      (Geodesic.curveExpression physicalMetric.factor physicalMetric.connection data acceleration 0 1)
  /-- The complete original intrinsic programme observation. -/
  intrinsicObservation : intrinsicProgram.Observation

set_option genInjectivity false in
/-- Retained three-entry intrinsic, angular, active connection and exterior observation folds. -/
structure SideFolds
    {intrinsicPrograms : Fin 3 → RefinementProgram}
    (intrinsicObservations : ∀ position : Fin 3, (intrinsicPrograms position).Observation)
    {programs : Fin 6 → RefinementProgram}
    (observations : ∀ index : Fin 6, (programs index).Observation)
    {connectionPrograms : Fin 3 → RefinementProgram}
    (connectionObservations : ∀ position : Fin 3, (connectionPrograms position).Observation) where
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

set_option genInjectivity false in
/-- Retained positive-curvature, half-period, corner-fold and face-excess heads and readbacks. -/
structure CornerExcess (areaHead : CoherentNamed) (periodHead : CoherentNamed)
    {programs : Fin 6 → RefinementProgram}
    (observations : ∀ index : Fin 6, (programs index).Observation) where
  /-- The supplied original positive-curvature head. -/
  positiveCurvature : CoherentNamed
  /-- The exact original construction equation for the retained positive curvature head. -/
  positiveOriginal : positiveCurvature = CoherentNamed.neg areaHead
  /-- The same retained original physical half-unit head. -/
  half : CoherentNamed
  /-- The genuine retained twice-half comparison to the same original period. -/
  twiceHalf : NamedEquivalent (CoherentNamed.add half half).name periodHead.name
  /-- The three original physical corner heads in vertex order. -/
  cornerHeads : Fin 3 → CoherentNamed
  /-- The original geometric caches of those same corner heads. -/
  cornerViews : Fin 3 → GeometricApproximation
  /-- The exact original construction equation for the retained corner heads. -/
  cornerOriginal : ∀ position, cornerHeads position =
      CoherentNamed.add half (CoherentNamed.neg (observations (exterior position)).output)
  /-- The retained original three-corner observation fold. -/
  cornerWhole : Sum.ObservedFold cornerHeads cornerViews [0, 1, 2]
  /-- The same original face-excess head. -/
  excess : CoherentNamed
  /-- The exact original construction equation for the retained excess. -/
  excessOriginal : excess = CoherentNamed.add cornerWhole.value (CoherentNamed.neg half)

set_option genInjectivity false in
/-- The three rational vertices of a reference triangle. -/
structure ReferenceVertices where
  /-- The original reference vertex a. -/
  a : Point Rational
  /-- The original reference vertex b. -/
  b : Point Rational
  /-- The original reference vertex c. -/
  c : Point Rational

set_option genInjectivity false in
/-- Positivity laws for the parameter, reference Gram form and parameter-map factor of `ReferenceTriangle`. -/
structure ReferenceTriangleLaws (parameter : Rational) (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) : Prop where
  /-- The original quadratic parameter is strictly positive. -/
  positive : 0 < parameter
  /-- The original reference form is positive. -/
  formPositive : form.Positive
  /-- The genuine original change positive certificate. -/
  changePositive : 0 < change.factor

set_option genInjectivity false in
/-- Retained oriented reference triangle, Gram form, parameter map and reference frame. -/
structure ReferenceTriangle (parameter : Rational) where
  /-- The original reference Gram form. -/
  form : Gram Rational
  /-- The three original reference vertices. -/
  vertices : ReferenceVertices
  /-- The retained original axis. -/
  axis : Point Rational
  /-- The original positive reference-to-coframe parameter map. -/
  change : Pair.ParameterMap Rational form.determinant parameter
  /-- The original oriented reference triangle and its retained corner caches. -/
  triangle : Dissection form vertices.a vertices.b vertices.c
  /-- The original reference frame at its same retained axis and parameter map. -/
  referenceFrame : Gram.Frame form change axis
  /-- Positivity laws for the parameter, reference Gram form and parameter-map factor. -/
  laws : ReferenceTriangleLaws parameter form change

namespace ReferenceTriangle

/-- The original quadratic parameter is strictly positive. -/
theorem positive {parameter : Rational} (ref : ReferenceTriangle parameter) : 0 < parameter :=
  ref.laws.positive

/-- The original reference vertex a. -/
abbrev a {parameter : Rational} (ref : ReferenceTriangle parameter) : Point Rational :=
  ref.vertices.a

/-- The original reference vertex b. -/
abbrev b {parameter : Rational} (ref : ReferenceTriangle parameter) : Point Rational :=
  ref.vertices.b

/-- The original reference vertex c. -/
abbrev c {parameter : Rational} (ref : ReferenceTriangle parameter) : Point Rational :=
  ref.vertices.c

/-- The original reference form is positive. -/
theorem formPositive {parameter : Rational} (ref : ReferenceTriangle parameter) : ref.form.Positive :=
  ref.laws.formPositive

/-- The genuine original change positive certificate. -/
theorem changePositive {parameter : Rational} (ref : ReferenceTriangle parameter) : 0 < ref.change.factor :=
  ref.laws.changePositive

end ReferenceTriangle

set_option genInjectivity false in
/-- Uniform positivity and squared-mixed-entry bounds for the six pointwise coframe forms. -/
structure CoframeBounds where
  /-- The retained uniform positive lower bound on the leading Gram entry. -/
  lowerA : Rational
  /-- The retained uniform positive lower bound on the parameter-map factor. -/
  lowerD : Rational
  /-- The retained uniform nonnegative upper bound on the squared mixed Gram entry. -/
  ceiling : Rational
  /-- The genuine original positive lower-bound certificate for the leading entry. -/
  positiveA : 0 < lowerA
  /-- The genuine original positive lower-bound certificate for the factor. -/
  positiveD : 0 < lowerD
  /-- The retained original ceiling nonnegativity certificate. -/
  ceilingNonnegative : 0 ≤ ceiling

set_option genInjectivity false in
/-- Retained raw ray curve, matrix image, target preparation, scans and base map for one word slot. -/
structure RayCurves (parameter : Rational) where
  /-- The original chronological side or exterior ray curve. -/
  curve : RationalCurve
  /-- The supplied complete preparation of that same original ray curve. -/
  ray : Prepared curve 0 1
  /-- The independent original ray comparison, including its full signed lift. -/
  raw : Comparison ray.edge parameter
  /-- The retained coframe matrix expression for this slot. -/
  matrix : Matrix (RationalFunction 2)
  /-- The original matrix-image construction at that same ray preparation. -/
  image : ray.MatrixImage matrix
  /-- The supplied complete original image preparation. -/
  target : Prepared image.horizontal.curve 0 1
  /-- The independent original image scan, including open endpoint carries. -/
  scan : Comparison target.edge parameter
  /-- The original positional base map, distinct from its ray field. -/
  base : RationalMap

namespace RayFrame

set_option genInjectivity false in
/-- Pointwise source, base-map and matrix domains together with the matrix-to-coframe reading on the unit interval. -/
structure Domains {parameter : Rational} (coframe : Point Rational → Matrix Rational)
    (curves : RayCurves parameter) : Prop where
  /-- The actual original source denominator domain on the unit interval. -/
  sourceDefined : ∀ time : UnitTime, curves.curve.denominatorAt time.val ≠ 0
  /-- The actual original base map domain on the unit interval. -/
  baseDefined : ∀ time : UnitTime, curves.base.Defined (⟨time.val, 0⟩ : Point Rational)
  /-- The actual original matrix expression domain on the unit interval. -/
  matrixDefined : ∀ time : UnitTime, Matrix.RationalFunctions.Defined curves.matrix
      (Point.environment (⟨time.val, 0⟩ : Point Rational))
  /-- The retained original matrix-to-coframe reading along the unit interval. -/
  matrixReading : ∀ time : UnitTime, Matrix.RationalFunctions.eval
      (Point.environment (⟨time.val, 0⟩ : Point Rational)) curves.matrix =
        coframe (curves.base.eval (⟨time.val, 0⟩ : Point Rational))

set_option genInjectivity false in
/-- Retained pointwise metric Gram forms, determinant parameter maps, frames and coframe readbacks. -/
structure GramFrames {parameter : Rational} (coframe : Point Rational → Matrix Rational)
    (curves : RayCurves parameter) where
  /-- The original pointwise metric Gram forms along this base path. -/
  form : UnitTime → Gram Rational
  /-- The retained original determinant parameter maps along this base path. -/
  change : ∀ time, Pair.ParameterMap Rational (form time).determinant parameter
  /-- The retained pointwise frames for those same forms and parameter maps. -/
  frame : ∀ time, Gram.Frame (form time) (change time) (⟨1, 0⟩ : Point Rational)
  /-- The retained original coframe-to-frame reading along the unit interval. -/
  frameReading : ∀ time,
      coframe (curves.base.eval (⟨time.val, 0⟩ : Point Rational)) = (frame time).map.matrix

set_option genInjectivity false in
/-- Retained Gram-entry and parameter-factor scalar functions together with their readbacks and uniform bounds. -/
structure Coefficients {parameter : Rational} (bounds : CoframeBounds) (form : UnitTime → Gram Rational)
    (change : ∀ time, Pair.ParameterMap Rational (form time).determinant parameter) where
  /-- The retained original leading Gram-entry function. -/
  first : Rational → Rational
  /-- The retained original mixed Gram-entry function. -/
  mixed : Rational → Rational
  /-- The retained original parameter-factor function. -/
  last : Rational → Rational
  /-- The retained original coefficient readbacks along the unit interval. -/
  coefficients : ∀ time, (form time).matrix.a = first time.val ∧
      (form time).matrix.b = mixed time.val ∧ (change time).factor = last time.val
  /-- The retained uniform Gram-entry and factor bounds along the unit interval. -/
  bound : ∀ time : UnitTime, bounds.lowerA ≤ first time.val ∧ bounds.lowerD ≤ last time.val ∧
      mixed time.val ^ 2 ≤ bounds.ceiling

end RayFrame

set_option genInjectivity false in
/-- Retained pointwise domain, coframe matrix reading, Gram frame and coefficient bounds for one ray slot. -/
structure RayFrame {parameter : Rational} (coframe : Point Rational → Matrix Rational)
    (bounds : CoframeBounds) (curves : RayCurves parameter) where
  /-- Pointwise source, base-map and matrix domains and matrix-to-coframe reading. -/
  domains : RayFrame.Domains coframe curves
  /-- Pointwise metric Gram forms, parameter maps, frames and coframe-to-frame readbacks. -/
  gram : RayFrame.GramFrames coframe curves
  /-- Retained leading, mixed and parameter-factor functions with readbacks and uniform bounds. -/
  entryBounds : RayFrame.Coefficients bounds gram.form gram.change

namespace RayFrame

variable {parameter : Rational} {coframe : Point Rational → Matrix Rational}
  {bounds : CoframeBounds} {curves : RayCurves parameter}

/-- The actual original source denominator domain on the unit interval. -/
theorem sourceDefined (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    curves.curve.denominatorAt time.val ≠ 0 :=
  saved.domains.sourceDefined time

/-- The actual original base map domain on the unit interval. -/
theorem baseDefined (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    curves.base.Defined (⟨time.val, 0⟩ : Point Rational) :=
  saved.domains.baseDefined time

/-- The actual original matrix expression domain on the unit interval. -/
theorem matrixDefined (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    Matrix.RationalFunctions.Defined curves.matrix (Point.environment (⟨time.val, 0⟩ : Point Rational)) :=
  saved.domains.matrixDefined time

/-- The retained original matrix-to-coframe reading along the unit interval. -/
theorem matrixReading (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    Matrix.RationalFunctions.eval (Point.environment (⟨time.val, 0⟩ : Point Rational)) curves.matrix =
      coframe (curves.base.eval (⟨time.val, 0⟩ : Point Rational)) :=
  saved.domains.matrixReading time

/-- The original pointwise metric Gram forms along this base path. -/
abbrev form (saved : RayFrame coframe bounds curves) : UnitTime → Gram Rational :=
  saved.gram.form

/-- The retained original determinant parameter maps along this base path. -/
abbrev change (saved : RayFrame coframe bounds curves) :
    ∀ time, Pair.ParameterMap Rational (saved.form time).determinant parameter :=
  saved.gram.change

/-- The retained pointwise frames for those same forms and parameter maps. -/
abbrev frame (saved : RayFrame coframe bounds curves) :
    ∀ time, Gram.Frame (saved.form time) (saved.change time) (⟨1, 0⟩ : Point Rational) :=
  saved.gram.frame

/-- The retained original coframe-to-frame reading along the unit interval. -/
theorem frameReading (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    coframe (curves.base.eval (⟨time.val, 0⟩ : Point Rational)) = (saved.frame time).map.matrix :=
  saved.gram.frameReading time

/-- The retained original leading Gram-entry function. -/
abbrev first (saved : RayFrame coframe bounds curves) : Rational → Rational :=
  saved.entryBounds.first

/-- The retained original mixed Gram-entry function. -/
abbrev mixed (saved : RayFrame coframe bounds curves) : Rational → Rational :=
  saved.entryBounds.mixed

/-- The retained original parameter-factor function. -/
abbrev last (saved : RayFrame coframe bounds curves) : Rational → Rational :=
  saved.entryBounds.last

/-- The retained original coefficient readbacks along the unit interval. -/
theorem coefficients (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    (saved.form time).matrix.a = saved.first time.val ∧
      (saved.form time).matrix.b = saved.mixed time.val ∧ (saved.change time).factor = saved.last time.val :=
  saved.entryBounds.coefficients time

/-- The retained uniform Gram-entry and factor bounds along the unit interval. -/
theorem bound (saved : RayFrame coframe bounds curves) (time : UnitTime) :
    bounds.lowerA ≤ saved.first time.val ∧ bounds.lowerD ≤ saved.last time.val ∧
      saved.mixed time.val ^ 2 ≤ bounds.ceiling :=
  saved.entryBounds.bound time

end RayFrame

set_option genInjectivity false in
/-- Retained adjacent base-point and scaled ray-chart meetings around the six-slot cycle. -/
structure RayMeetings {parameter : Rational} (curves : Fin 6 → RayCurves parameter) where
  /-- Adjacent original base maps meet at their endpoints around the six-slot cycle. -/
  baseMeetings : ∀ index, (curves index).base.eval (⟨1, 0⟩ : Point Rational) =
      (curves (JacobianTriangle.successor index)).base.eval (⟨0, 0⟩ : Point Rational)
  /-- The retained positive scaling factors relating adjacent ray chart endpoints. -/
  rayFactors : Fin 6 → Rational
  /-- Each adjacent ray scaling factor is strictly positive. -/
  rayPositive : ∀ index, 0 < rayFactors index
  /-- Adjacent original ray chart endpoints agree up to their positive scaling factor. -/
  rayMeetings : ∀ index, (curves (JacobianTriangle.successor index)).ray.chartPoint 0 =
      ⟨rayFactors index * ((curves index).ray.chartPoint 1).x,
        rayFactors index * ((curves index).ray.chartPoint 1).y⟩

set_option genInjectivity false in
/-- Retained positive reference-triangle scaling factors and value equations for one side and exterior pair. -/
structure RayFactor {parameter : Rational} (reference : ReferenceTriangle parameter) (position : Fin 3)
    (sideRay exteriorRay : RayCurves parameter) where
  /-- The retained original positive scaling function along this side ray. -/
  sideFactor : Rational → Rational
  /-- The retained original positive scaling factor along this exterior ray. -/
  exteriorFactor : Rational
  /-- The side scaling function is strictly positive on the scanned ray interval. -/
  sidePositive : ∀ time, sideRay.raw.interval.Contains time → 0 < sideFactor time
  /-- The exterior scaling factor is strictly positive. -/
  exteriorPositive : 0 < exteriorFactor
  /-- The side ray values agree with the positively scaled reference triangle edge vector. -/
  sideValue : ∀ time, Path.value sideRay.ray.edge parameter time =
      let vector := transform reference.referenceFrame.map.matrix (reference.triangle.edgeVectorAt position)
      Pair.scale (sideFactor time) ⟨vector.x, vector.y⟩
  /-- The exterior ray values agree with the positively scaled reference exterior chord. -/
  exteriorValue : ∀ time, Path.value exteriorRay.ray.edge parameter time =
      let first := transform reference.referenceFrame.map.matrix
        (opposite (reference.triangle.rightVectorAt position))
      let last := transform reference.referenceFrame.map.matrix (reference.triangle.edgeVectorAt position)
      Pair.scale exteriorFactor
        ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩

set_option genInjectivity false in
/-- Retained six-slot reference-triangle ray geometry, pointwise coframes, bounds and meetings. -/
structure RayGeometry (parameter : Rational) where
  /-- The oriented reference triangle, Gram form, parameter map and reference frame. -/
  reference : ReferenceTriangle parameter
  /-- The uniform positivity and mixed-entry ceiling bounds for the pointwise coframes. -/
  bounds : CoframeBounds
  /-- The original pointwise coframe matrix values. -/
  coframe : Point Rational → Matrix Rational
  /-- The six original ray curves, matrix images, target preparations, scans and base maps. -/
  curves : Fin 6 → RayCurves parameter
  /-- The pointwise domain, matrix reading, Gram frame and coefficient bounds for each slot. -/
  frames : ∀ index, RayFrame coframe bounds (curves index)
  /-- The adjacent base-point and positively scaled ray-endpoint meetings. -/
  meetings : RayMeetings curves
  /-- The positive reference-triangle scaling factors and value equations per side/exterior pair. -/
  factors : ∀ position : Fin 3, RayFactor reference position (curves (side position))
      (curves (exterior position))
  /-- The original closed chronological ray incidence and both unchanged outer phases. -/
  rawPath : PathBoundary.PathEndpoints
      (fun index => (curves index).raw.traversal.initial.direction)
      (fun index => (curves index).raw.traversal.terminal.direction) JacobianTriangle.word
      (curves 0).raw.traversal.initial.direction (curves 0).raw.traversal.initial.direction

set_option genInjectivity false in
/-- Retained cover-source and chord banks for one prepared coframe image ray. -/
structure RayCover (parameter : Rational) {curve : RationalCurve} (target : Prepared curve 0 1) where
  /-- The retained original cover interval. -/
  interval : Interval.Bounds
  /-- The retained original positive-pivot cover. -/
  cover : Path.Cover target.edge interval
  /-- The retained original cover-leaf list. -/
  leaves : List (Path.Cover.Leaf target.edge)
  /-- The retained original signed physical leaf intervals. -/
  physical : Fin leaves.length → Partition.Interval
  /-- The retained original raw turning expression. -/
  rawExpression : RationalPolynomial
  /-- The retained original floor bound. -/
  floor : Rational
  /-- The retained original upper bound. -/
  upper : Rational
  /-- The retained original numerator factor. -/
  numeratorFactor : Rational
  /-- The existing cover-source bank over the same image preparation and cover. -/
  bank : CoverSources target interval cover leaves physical rawExpression floor upper numeratorFactor
  /-- The retained original chord construction for that same source bank. -/
  chords : Chords bank parameter

set_option genInjectivity false in
/-- Retained cover scan, derivative, raw-expression and angular programme caches for one ray slot. -/
structure RayCoverReadback {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) where
  /-- The retained original cover scan. -/
  coverScan : Comparison target.edge parameter
  /-- The retained original cover interval readback. -/
  coverInterval : coverScan.interval = cover.interval
  /-- The exact original construction equation for the retained cover. -/
  coverOriginal : cover.cover = Eq.ndrec (motive := fun span => Path.Cover target.edge span)
      coverScan.traversal.cover coverInterval
  /-- The retained original root partial derivatives. -/
  rootPartials : VectorData CoordinatePolynomial 2
  /-- The exact original construction equation for the retained root partials. -/
  rootPartialsOriginal : rootPartials = target.edge.derivatives
  /-- The exact original construction equation for the retained raw expression. -/
  rawOriginal : cover.rawExpression = target.turningExpression rootPartials parameter
  /-- The original angular or exterior programme for this ray slot. -/
  program : RefinementProgram
  /-- Admission of that same programme to its actual original turning coefficient. -/
  admitted : program.Admits (target.turningCoefficient parameter)
  /-- The complete original programme observation. -/
  observation : program.Observation

set_option genInjectivity false in
/-- Retained paired partial derivatives, pivot/transverse polynomials, derivatives and quotient bounds. -/
structure RayLeafSideData (interval : Interval.Bounds) where
  /-- The retained original paired partial derivatives. -/
  partials : VectorData CoordinatePolynomial 2
  /-- The retained original pivot polynomial. -/
  pivot : CoordinatePolynomial
  /-- The retained original transverse polynomial. -/
  transverse : CoordinatePolynomial
  /-- The retained original pivot derivative polynomial. -/
  pivotDerivative : CoordinatePolynomial
  /-- The retained original transverse derivative polynomial. -/
  transverseDerivative : CoordinatePolynomial
  /-- The retained original quotient value and derivative bounds. -/
  values : Quotient.Values transverse pivot transverseDerivative pivotDerivative interval

set_option genInjectivity false in
/-- Exact construction equations certifying all retained derivative and coordinate caches of one leaf side. -/
structure RayLeafSideLaws {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (leaf : Fin cover.leaves.length) (side : Fin 2)
    (data : RayLeafSideData (cover.chords.pairedIntervals leaf side)) : Prop where
  /-- The exact original construction equation for the retained partials. -/
  partials_eq : data.partials = (cover.chords.pairedPreparations leaf side).edge.derivatives
  /-- The exact original construction equation for the retained pivot polynomial. -/
  pivot_eq : data.pivot = if (cover.chords.cell leaf).axis then
      (cover.chords.pairedPreparations leaf side).edge.imagPart else
        (cover.chords.pairedPreparations leaf side).edge.realPart
  /-- The exact original construction equation for the retained transverse polynomial. -/
  transverse_eq : data.transverse = if (cover.chords.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (cover.chords.pairedPreparations leaf side).edge.realPart else
        (cover.chords.pairedPreparations leaf side).edge.imagPart
  /-- The exact original construction equation for the retained pivot derivative. -/
  pivotDerivative_eq : data.pivotDerivative = Dense.Derivative.derivative data.pivot
  /-- The exact original construction equation for the retained transverse derivative. -/
  transverseDerivative_eq : data.transverseDerivative = Dense.Derivative.derivative data.transverse

set_option genInjectivity false in
/-- Retained paired derivative and quotient caches for one side of one cover leaf. -/
structure RayLeafSide {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (leaf : Fin cover.leaves.length) (side : Fin 2) where
  /-- The six retained paired derivative, coordinate polynomial and quotient-bound caches. -/
  data : RayLeafSideData (cover.chords.pairedIntervals leaf side)
  /-- The five exact construction equations for the retained side caches. -/
  laws : RayLeafSideLaws cover leaf side data

namespace RayLeafSide

/-- The retained original paired partial derivatives. -/
abbrev partials {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) : VectorData CoordinatePolynomial 2 :=
  entry.data.partials

/-- The retained original pivot polynomial. -/
abbrev pivot {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) : CoordinatePolynomial :=
  entry.data.pivot

/-- The retained original transverse polynomial. -/
abbrev transverse {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) : CoordinatePolynomial :=
  entry.data.transverse

/-- The retained original pivot derivative polynomial. -/
abbrev pivotDerivative {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) : CoordinatePolynomial :=
  entry.data.pivotDerivative

/-- The retained original transverse derivative polynomial. -/
abbrev transverseDerivative {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) : CoordinatePolynomial :=
  entry.data.transverseDerivative

/-- The retained original quotient value and derivative bounds. -/
abbrev values {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    Quotient.Values entry.transverse entry.pivot entry.transverseDerivative entry.pivotDerivative
      (cover.chords.pairedIntervals leaf side) :=
  entry.data.values

/-- The exact original construction equation for the retained partials. -/
theorem partialsOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    entry.partials = (cover.chords.pairedPreparations leaf side).edge.derivatives :=
  entry.laws.partials_eq

/-- The exact original construction equation for the retained pivot polynomial. -/
theorem pivotOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    entry.pivot = if (cover.chords.cell leaf).axis then
      (cover.chords.pairedPreparations leaf side).edge.imagPart else
        (cover.chords.pairedPreparations leaf side).edge.realPart :=
  entry.laws.pivot_eq

/-- The exact original construction equation for the retained transverse polynomial. -/
theorem transverseOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    entry.transverse = if (cover.chords.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (cover.chords.pairedPreparations leaf side).edge.realPart else
        (cover.chords.pairedPreparations leaf side).edge.imagPart :=
  entry.laws.transverse_eq

/-- The exact original construction equation for the retained pivot derivative. -/
theorem pivotDerivativeOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    entry.pivotDerivative = Dense.Derivative.derivative entry.pivot :=
  entry.laws.pivotDerivative_eq

/-- The exact original construction equation for the retained transverse derivative. -/
theorem transverseDerivativeOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} {side : Fin 2}
    (entry : RayLeafSide cover leaf side) :
    entry.transverseDerivative = Dense.Derivative.derivative entry.transverse :=
  entry.laws.transverseDerivative_eq

end RayLeafSide

set_option genInjectivity false in
/-- Admission and scale readback laws for `RayLeaf`. -/
structure RayLeafLaws {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (leaf : Fin cover.leaves.length)
    (chordProgram : RefinementProgram) (sides : ∀ side : Fin 2, RayLeafSide cover leaf side)
    (radius factor : Rational) (common : RefinementProgram) : Prop where
  /-- The retained original chord programme admission. -/
  chordAdmitted : chordProgram.Admits ((cover.chords.preparations.get leaf).turningCoefficient parameter)
  /-- The exact original construction equation for the retained radius. -/
  radius_eq : radius = (sides 0).values.numeratorBounds.value /
      (cover.chords.cell leaf).pivotCertificate.squaredFloor + 1
  /-- The exact original construction equation for the retained factor. -/
  factor_eq : factor = 1 / (2 * radius)
  /-- The retained original common programme admission. -/
  commonAdmitted : common.Admits (fun time =>
      (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))

set_option genInjectivity false in
/-- Retained observation, chord, paired quotient and common programme caches for one cover leaf. -/
structure RayLeaf {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (leaf : Fin cover.leaves.length) where
  /-- The complete original cover-leaf observation. -/
  observation : (cover.bank.sources.get leaf).program.Observation
  /-- The original chord programme at its genuine retained preparation. -/
  chordProgram : RefinementProgram
  /-- The complete original chord-programme observation. -/
  chordObservation : chordProgram.Observation
  /-- The two paired side quotient caches for this cover leaf. -/
  sides : ∀ side : Fin 2, RayLeafSide cover leaf side
  /-- The retained original symmetric slope radius. -/
  radius : Rational
  /-- The retained original reciprocal diameter factor. -/
  factor : Rational
  /-- The retained original common comparison programme. -/
  common : RefinementProgram
  /-- Admission and scale readback laws for this cover leaf. -/
  laws : RayLeafLaws cover leaf chordProgram sides radius factor common

namespace RayLeaf

/-- The retained original chord programme admission. -/
theorem chordAdmitted {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} (entry : RayLeaf cover leaf) :
    entry.chordProgram.Admits ((cover.chords.preparations.get leaf).turningCoefficient parameter) :=
  entry.laws.chordAdmitted

/-- The exact original construction equation for the retained radius. -/
theorem radiusOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} (entry : RayLeaf cover leaf) :
    entry.radius = (entry.sides 0).values.numeratorBounds.value /
      (cover.chords.cell leaf).pivotCertificate.squaredFloor + 1 :=
  entry.laws.radius_eq

/-- The exact original construction equation for the retained factor. -/
theorem factorOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} (entry : RayLeaf cover leaf) :
    entry.factor = 1 / (2 * entry.radius) :=
  entry.laws.factor_eq

/-- The retained original common programme admission. -/
theorem commonAdmitted {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} {leaf : Fin cover.leaves.length} (entry : RayLeaf cover leaf) :
    entry.common.Admits (fun time =>
      (⟨2 * entry.radius / (1 + parameter * (-entry.radius + 2 * entry.radius * time) ^ 2), 0⟩ : Canonical)) :=
  entry.laws.commonAdmitted

end RayLeaf

set_option genInjectivity false in
/-- Retained leaf-order folds, affine interval normalizations and leaf word for one ray slot. -/
structure RayNormalization {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (leaves : ∀ leaf : Fin cover.leaves.length, RayLeaf cover leaf)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (1 - 0 : Rational)⁻¹) where
  /-- The retained original ordered leaf positions. -/
  positions : List (Fin cover.leaves.length)
  /-- The exact original construction equation for the retained positions. -/
  positionsOriginal : positions = cover.chords.positions
  /-- The supplied original ordered leaf observation fold. -/
  leafFold : Sum.ObservedFold (fun leaf => (leaves leaf).observation.output)
      (fun leaf => (leaves leaf).observation.geometric) positions
  /-- The supplied original ordered chord observation fold. -/
  chordFold : Sum.ObservedFold (fun leaf => (leaves leaf).chordObservation.output)
      (fun leaf => (leaves leaf).chordObservation.geometric) positions
  /-- The retained original normalized physical leaf intervals. -/
  normalized : List Partition.Interval
  /-- The retained original leaf occurrence map indexing normalized intervals. -/
  occurrences : Fin normalized.length → Fin cover.leaves.length
  /-- The retained original position inventory equation. -/
  inventory : positions = List.ofFn occurrences
  /-- The exact original construction equation for each normalized interval. -/
  normalizedOriginal : ∀ leaf : Fin normalized.length,
      normalized[leaf.val]'leaf.isLt = Partition.Affine.normalize ⟨0, 1⟩ reciprocal reciprocalOriginal
        (cover.physical (occurrences leaf))
  /-- The retained original leaf programme word. -/
  leafWord : List RefinementProgram
  /-- The exact original construction equation for the retained leaf word. -/
  leafWordOriginal : leafWord = positions.map (fun leaf => (cover.bank.sources.get leaf).program)

set_option genInjectivity false in
/-- Retained per-leaf radial partitions, cell programmes, tables and programme columns for one ray slot. -/
structure RayRadialProgramTables {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) where
  /-- The retained original per-leaf radial axis partitions. -/
  parts : DependentVector fun leaf : Fin cover.leaves.length =>
      AxisPartition 0 1 (cuts (cover.chords.first leaf) (cover.chords.last leaf))
  /-- The existing radial-cell programmes, with their original partition and endpoint parents. -/
  radial : DependentVector fun leaf : Fin cover.leaves.length =>
      CellPrograms (cover.chords.curves leaf) (cover.chords.first leaf) (cover.chords.last leaf)
        parameter (parts.get leaf)
  /-- The retained original radial-cell programme tables. -/
  tables : CellPrograms.Tables radial
  /-- The retained original radial-cell programme columns. -/
  cellPrograms : DependentVector fun leaf : Fin cover.leaves.length =>
      VectorData RefinementProgram (parts.get leaf).count

set_option genInjectivity false in
/-- Exact construction equations for the programme columns, row words and cell list of `RayRadialCells`. -/
structure RayRadialCellsLaws {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) (programTables : RayRadialProgramTables cover)
    (rowWords : Fin cover.leaves.length → List RefinementProgram)
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := cover.chords.first) (finishes := cover.chords.last) programTables.parts)) : Prop where
  /-- The exact original construction equation for the retained cell programmes. -/
  cellPrograms_eq : ∀ leaf,
      programTables.cellPrograms.get leaf =
        (CellPrograms.Tables.programs programTables.radial programTables.tables).get leaf
  /-- The exact original construction equation for the retained row words. -/
  rowWords_eq : ∀ leaf, rowWords leaf = List.ofFn (programTables.cellPrograms.get leaf)
  /-- The exact original construction equation for the retained cells list. -/
  cells_eq : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := cover.chords.first) (finishes := cover.chords.last) programTables.parts cover.chords.positions

set_option genInjectivity false in
/-- Retained radial-cell partitions, tables, observations and folds for one ray slot. -/
structure RayRadialCells {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (cover : RayCover parameter target) where
  /-- The retained per-leaf radial partitions, cell programmes, tables and programme columns. -/
  programTables : RayRadialProgramTables cover
  /-- The complete original radial-cell observations. -/
  cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := cover.chords.first) (finishes := cover.chords.last) programTables.parts,
        ((programTables.cellPrograms.get cell.1) cell.2).Observation
  /-- The retained original per-leaf radial programme words. -/
  rowWords : Fin cover.leaves.length → List RefinementProgram
  /-- The supplied original per-leaf radial observation folds. -/
  rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
        (List.ofFn fun cell : Fin (programTables.parts.get leaf).count => cell)
  /-- The retained original chronological radial cell occurrences. -/
  cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := cover.chords.first) (finishes := cover.chords.last) programTables.parts)
  /-- The supplied original whole radial-cell observation fold. -/
  cellFolds : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells
  /-- Exact construction equations for the programme columns, row words and cell list. -/
  laws : RayRadialCellsLaws cover programTables rowWords cells

namespace RayRadialCells

/-- The retained original per-leaf radial axis partitions. -/
abbrev parts {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    DependentVector fun leaf : Fin cover.leaves.length =>
      AxisPartition 0 1 (cuts (cover.chords.first leaf) (cover.chords.last leaf)) :=
  entry.programTables.parts

/-- The existing radial-cell programmes, with their original partition and endpoint parents. -/
abbrev radial {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    DependentVector fun leaf : Fin cover.leaves.length =>
      CellPrograms (cover.chords.curves leaf) (cover.chords.first leaf) (cover.chords.last leaf)
        parameter (entry.parts.get leaf) :=
  entry.programTables.radial

/-- The retained original radial-cell programme tables. -/
abbrev tables {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    CellPrograms.Tables entry.radial :=
  entry.programTables.tables

/-- The retained original radial-cell programme columns. -/
abbrev cellPrograms {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    DependentVector fun leaf : Fin cover.leaves.length =>
      VectorData RefinementProgram (entry.parts.get leaf).count :=
  entry.programTables.cellPrograms

/-- The exact original construction equation for the retained cell programmes. -/
theorem cellProgramsOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    ∀ leaf, entry.cellPrograms.get leaf = (CellPrograms.Tables.programs entry.radial entry.tables).get leaf :=
  entry.laws.cellPrograms_eq

/-- The exact original construction equation for the retained row words. -/
theorem rowWordsOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    ∀ leaf, entry.rowWords leaf = List.ofFn (entry.cellPrograms.get leaf) :=
  entry.laws.rowWords_eq

/-- The exact original construction equation for the retained cells list. -/
theorem cellsOriginal {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    {cover : RayCover parameter target} (entry : RayRadialCells cover) :
    entry.cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := cover.chords.first) (finishes := cover.chords.last) entry.parts cover.chords.positions :=
  entry.laws.cells_eq

end RayRadialCells

set_option genInjectivity false in
/-- Retained initial and terminal canonical endpoint observations and geometric comparisons for one ray. -/
structure RayEndpoints {parameter : Rational} {curve : RationalCurve} {target : Prepared curve 0 1}
    (scan : Comparison target.edge parameter) (canonical : Source parameter)
    (periodView : CoherentNamed × GeometricApproximation) where
  /-- The original complete initial endpoint observation. -/
  initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction
  /-- The original complete terminal endpoint observation. -/
  terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction
  /-- The paid original initial endpoint-to-geometric comparison. -/
  initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name
  /-- The paid original terminal endpoint-to-geometric comparison. -/
  terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name

set_option genInjectivity false in
/-- Retained canonical period source, programme, view and unit-interval reciprocal for the six-ray word. -/
structure WordPeriod (parameter : Rational) where
  /-- The retained original unit-interval reciprocal. -/
  reciprocal : Rational
  /-- The exact original construction equation for the retained reciprocal. -/
  reciprocalOriginal : reciprocal = (1 - 0 : Rational)⁻¹
  /-- The original canonical period source in the same positive quadratic parameter. -/
  canonical : Source parameter
  /-- The retained original canonical period programme. -/
  periodProgram : CertifiedProgram.Program periodOperations
  /-- The exact original construction equation for the retained period programme. -/
  periodOriginal : periodProgram = canonical.periodProgram
  /-- The same original period head and geometric cache. -/
  periodView : CoherentNamed × GeometricApproximation
  /-- The retained original period output readback. -/
  periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word
  /-- The retained original period geometric readback. -/
  periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word
  /-- The paid original period-to-geometric comparison. -/
  periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name

set_option genInjectivity false in
/-- Complete per-ray cover, readback, leaf, normalization, radial-cell and endpoint caches for one slot. -/
structure RaySource {parameter : Rational} (curves : RayCurves parameter) (period : WordPeriod parameter) where
  /-- The retained cover-source and chord banks for this ray slot. -/
  cover : RayCover parameter curves.target
  /-- The retained cover scan, derivative and angular programme caches for this ray slot. -/
  readback : RayCoverReadback cover
  /-- The per-leaf observation, chord, paired quotient and common programme caches. -/
  leaves : ∀ leaf : Fin cover.leaves.length, RayLeaf cover leaf
  /-- The leaf-order folds, affine interval normalizations and leaf programme word. -/
  normalization : RayNormalization cover leaves period.reciprocal period.reciprocalOriginal
  /-- The radial-cell partitions, tables, observations and folds for this ray slot. -/
  radial : RayRadialCells cover
  /-- The initial and terminal canonical endpoint observations and comparisons. -/
  endpoints : RayEndpoints curves.scan period.canonical period.periodView

set_option genInjectivity false in
/-- Retained canonical period, six per-ray admitted source bundles and whole word observation fold. -/
structure RayWord {parameter : Rational} (curves : Fin 6 → RayCurves parameter) where
  /-- The shared canonical period source, programme, view and unit-interval reciprocal. -/
  period : WordPeriod parameter
  /-- The six per-ray admitted source, leaf, radial-cell and endpoint bundles. -/
  sources : ∀ index : Fin 6, RaySource (curves index) period
  /-- The retained ordered observation fold of the same six source programmes. -/
  whole : Sum.ObservedFold (fun index => (sources index).readback.observation.output)
      (fun index => (sources index).readback.observation.geometric) JacobianTriangle.word

set_option genInjectivity false in
/-- Retained cell-side connection admissions, active boundary labels and physical-to-cell side alignment. -/
structure SideAlignment {parameter : Rational} (filling : GreenFilling)
    (physicalMetric : PhysicalMetric parameter)
    {targetCurves : Fin 3 → RationalCurve} {targets : ∀ position, Prepared (targetCurves position) 0 1}
    (sides : ∀ position, ActiveSide physicalMetric (targets position)) where
  /-- The original cell-side programmes admit the same physical connection form coefficient. -/
  cellAdmitted : ∀ cell slot, ((filling.sources.sidePrograms.get cell).get slot).Admits
      (RationalForm.coefficient physicalMetric.scaled.forms
        ((filling.mesh.cellCurves.get cell).get slot)
        ((filling.mesh.cellDifferentials.get cell).get slot))
  /-- The same three active side occurrences in their original order. -/
  labels : Fin 3 → Fin filling.cellCount × Fin 4
  /-- The exact original construction equation for the retained walk. -/
  walkOriginal : filling.walk.walk.readSteps filling.walk.active = List.ofFn labels
  /-- The active cell-side and physical side have the same actual unit-interval points. -/
  cellPoint : ∀ position time, 0 ≤ time → time ≤ 1 →
      (sides position).curve.point time =
        ((filling.mesh.cellCurves.get (labels position).1).get (labels position).2).point time
  /-- The active cell-side and physical side have the same actual original first jets. -/
  cellTangent : ∀ position time, 0 ≤ time → time ≤ 1 → (sides position).data.tangent time =
      ((filling.mesh.cellDifferentials.get (labels position).1).get (labels position).2).tangent time
  /-- The complete original active connection-programme observations. -/
  connectionObservations : ∀ position,
      (Family.SourceComparison.occurrenceProgram filling.sources.sidePrograms (labels position)).Observation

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
  /-- The six original triangle ray curves, pointwise coframe bounds and meetings. -/
  geometry : RayGeometry parameter
  /-- The retained canonical period, per-ray admitted source caches and whole word fold. -/
  word : RayWord geometry.curves
  /-- The original mapped Green filling, cell mesh, boundary walk and seam incidence. -/
  filling : GreenFilling
  /-- The original physical metric, curvature and scaled density factorization of the face. -/
  physicalMetric : PhysicalMetric parameter
  /-- The three original physical side curves, pointwise metric/frame data and intrinsic programmes. -/
  sides : ∀ position : Fin 3, ActiveSide physicalMetric (geometry.curves (side position)).target
  /-- The cell-side admission, active boundary labels and physical-to-cell side alignment. -/
  alignment : SideAlignment filling physicalMetric sides
  /-- The retained three-entry intrinsic, angular, active connection and exterior observation folds. -/
  folds : SideFolds (fun position => (sides position).intrinsicObservation)
      (fun index => (word.sources index).readback.observation) alignment.connectionObservations
  /-- The retained positive-curvature, half-period, corner-fold and face-excess heads. -/
  cornerExcess : CornerExcess filling.mesh.area.area word.period.periodView.1
      (fun index => (word.sources index).readback.observation)

namespace PhysicalInputs

variable {parameter : Rational}

/-- Read the same retained signed area whole from its original Green comparison. -/
@[expose] def areaHead (input : PhysicalInputs parameter) : CoherentNamed := input.filling.mesh.area.area

/-- Read the same retained positive-curvature head. -/
@[expose] def curvatureHead (input : PhysicalInputs parameter) : CoherentNamed :=
  input.cornerExcess.positiveCurvature

/-- Read the same intrinsic whole head from its original complete observation fold. -/
@[expose] def intrinsicHead (input : PhysicalInputs parameter) : CoherentNamed :=
  input.folds.intrinsicWhole.value

/-- Read one original intrinsic side output from its complete programme observation. -/
@[expose] def sideHead (input : PhysicalInputs parameter) (position : Fin 3) : CoherentNamed :=
  (input.sides position).intrinsicObservation.output

/-- Read one original intrinsic side geometric cache from that same complete observation. -/
@[expose] def sideView (input : PhysicalInputs parameter) (position : Fin 3) : GeometricApproximation :=
  (input.sides position).intrinsicObservation.geometric

/-- Adopt the complete original intrinsic side fold at its exact exposed head and view aliases. -/
@[expose] def sideFold (input : PhysicalInputs parameter) :
    Sum.ObservedFold input.sideHead input.sideView [0, 1, 2] := input.folds.intrinsicWhole

/-- Read the same original physical corner head at its genuine vertex position. -/
@[expose] def cornerHead (input : PhysicalInputs parameter) (position : Fin 3) : CoherentNamed :=
  input.cornerExcess.cornerHeads position

/-- Read the same corner whole head from its original complete observation fold. -/
@[expose] def cornerSum (input : PhysicalInputs parameter) : CoherentNamed :=
  input.cornerExcess.cornerWhole.value

/-- Read the original geometric cache of a physical corner at its genuine vertex position. -/
@[expose] def cornerView (input : PhysicalInputs parameter) (position : Fin 3) : GeometricApproximation :=
  input.cornerExcess.cornerViews position

/-- Adopt the complete original corner fold at its exact exposed head and view aliases. -/
@[expose] def cornerFold (input : PhysicalInputs parameter) :
    Sum.ObservedFold input.cornerHead input.cornerView [0, 1, 2] := input.cornerExcess.cornerWhole

/-- Read the same retained face-excess head. -/
@[expose] def excessHead (input : PhysicalInputs parameter) : CoherentNamed := input.cornerExcess.excess

/-- Derive the actual local physical source comparison from the retained original construction inputs.

The original coefficient, Green sewing, admitted angular source and framed
geodesic operations consume the stored caches. The same curvature,
intrinsic and corner/excess heads are read without rebuilding any metric,
curve, programme, observation, filling or fold. No local balance is stored
or supplied, and intended-face physical coverage remains independent.
-/
@[noinline] def curvature_geodesic_excess (input : PhysicalInputs parameter) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name :=
  let ref := input.geometry.reference
  let bnd := input.geometry.bounds
  let crv := input.geometry.curves
  let frm := input.geometry.frames
  let mtg := input.geometry.meetings
  let fac := input.geometry.factors
  let src := input.word.sources
  let per := input.word.period
  let fill := input.filling
  let pm := input.physicalMetric
  let sd := input.sides
  let al := input.alignment
  let fl := input.folds
  let ex := input.cornerExcess
  CoframeSources.curvature_geodesic_excess (parameter := parameter)
    (positive := ref.positive) (form := ref.form)
    (a := ref.a) (b := ref.b)
    (c := ref.c) (axis := ref.axis)
    (change := ref.change) (formPositive := ref.formPositive)
    (triangle := ref.triangle) (referenceFrame := ref.referenceFrame)
    (changePositive := ref.changePositive) (curves := fun index => (crv index).curve)
    (rays := fun index => (crv index).ray) (raw := fun index => (crv index).raw)
    (sideFactor := fun position => (fac position).sideFactor)
    (exteriorFactor := fun position => (fac position).exteriorFactor)
    (sidePositive := fun position => (fac position).sidePositive)
    (exteriorPositive := fun position => (fac position).exteriorPositive)
    (sideValue := fun position => (fac position).sideValue)
    (exteriorValue := fun position => (fac position).exteriorValue)
    (rawPath := input.geometry.rawPath) (matrices := fun index => (crv index).matrix)
    (images := fun index => (crv index).image) (targets := fun index => (crv index).target)
    (scans := fun index => (crv index).scan) (bases := fun index => (crv index).base)
    (coframe := input.geometry.coframe) (sourceDefined := fun index => (frm index).sourceDefined)
    (baseDefined := fun index => (frm index).baseDefined)
    (matrixDefined := fun index => (frm index).matrixDefined)
    (matrixReading := fun index => (frm index).matrixReading)
    (forms := fun index => (frm index).form)
    (changes := fun index => (frm index).change) (frames := fun index => (frm index).frame)
    (frameReading := fun index => (frm index).frameReading) (first := fun index => (frm index).first)
    (mixed := fun index => (frm index).mixed) (last := fun index => (frm index).last)
    (coefficients := fun index => (frm index).coefficients) (lowerA := bnd.lowerA)
    (lowerD := bnd.lowerD) (ceiling := bnd.ceiling)
    (positiveA := bnd.positiveA) (positiveD := bnd.positiveD)
    (ceilingNonnegative := bnd.ceilingNonnegative) (bounds := fun index => (frm index).bound)
    (baseMeetings := mtg.baseMeetings) (rayFactors := mtg.rayFactors)
    (rayPositive := mtg.rayPositive) (rayMeetings := mtg.rayMeetings)
    (intervals := fun index => (src index).cover.interval)
    (covers := fun index => (src index).cover.cover)
    (leaves := fun index => (src index).cover.leaves)
    (physical := fun index => (src index).cover.physical)
    (rawExpressions := fun index => (src index).cover.rawExpression)
    (floors := fun index => (src index).cover.floor)
    (uppers := fun index => (src index).cover.upper)
    (numeratorFactors := fun index => (src index).cover.numeratorFactor)
    (banks := fun index => (src index).cover.bank) (chords := fun index => (src index).cover.chords)
    (coverScans := fun index => (src index).readback.coverScan)
    (coverIntervals := fun index => (src index).readback.coverInterval)
    (coverOriginal := fun index => (src index).readback.coverOriginal)
    (rootPartials := fun index => (src index).readback.rootPartials)
    (rootPartialsOriginal := fun index => (src index).readback.rootPartialsOriginal)
    (rawOriginal := fun index => (src index).readback.rawOriginal)
    (programs := fun index => (src index).readback.program)
    (admitted := fun index => (src index).readback.admitted)
    (observations := fun index => (src index).readback.observation)
    (leafObservations := fun index leaf => ((src index).leaves leaf).observation)
    (chordPrograms := fun index leaf => ((src index).leaves leaf).chordProgram)
    (chordAdmitted := fun index leaf => ((src index).leaves leaf).chordAdmitted)
    (chordObservations := fun index leaf => ((src index).leaves leaf).chordObservation)
    (partials := fun index leaf side => (((src index).leaves leaf).sides side).partials)
    (partialsOriginal := fun index leaf side => (((src index).leaves leaf).sides side).partialsOriginal)
    (pivots := fun index leaf side => (((src index).leaves leaf).sides side).pivot)
    (transverses := fun index leaf side => (((src index).leaves leaf).sides side).transverse)
    (pivotDerivatives := fun index leaf side => (((src index).leaves leaf).sides side).pivotDerivative)
    (transverseDerivatives := fun index leaf side =>
      (((src index).leaves leaf).sides side).transverseDerivative)
    (pivotsOriginal := fun index leaf side => (((src index).leaves leaf).sides side).pivotOriginal)
    (transversesOriginal := fun index leaf side =>
      (((src index).leaves leaf).sides side).transverseOriginal)
    (pivotDerivativesOriginal := fun index leaf side =>
      (((src index).leaves leaf).sides side).pivotDerivativeOriginal)
    (transverseDerivativesOriginal := fun index leaf side =>
      (((src index).leaves leaf).sides side).transverseDerivativeOriginal)
    (values := fun index leaf side => (((src index).leaves leaf).sides side).values)
    (radii := fun index leaf => ((src index).leaves leaf).radius)
    (factors := fun index leaf => ((src index).leaves leaf).factor)
    (radiiOriginal := fun index leaf => ((src index).leaves leaf).radiusOriginal)
    (factorsOriginal := fun index leaf => ((src index).leaves leaf).factorOriginal)
    (common := fun index leaf => ((src index).leaves leaf).common)
    (commonAdmitted := fun index leaf => ((src index).leaves leaf).commonAdmitted)
    (positions := fun index => (src index).normalization.positions)
    (positionsOriginal := fun index => (src index).normalization.positionsOriginal)
    (leafFolds := fun index => (src index).normalization.leafFold)
    (chordFolds := fun index => (src index).normalization.chordFold)
    (reciprocal := per.reciprocal) (reciprocalOriginal := per.reciprocalOriginal)
    (normalized := fun index => (src index).normalization.normalized)
    (occurrences := fun index => (src index).normalization.occurrences)
    (inventory := fun index => (src index).normalization.inventory)
    (normalizedOriginal := fun index => (src index).normalization.normalizedOriginal)
    (leafWords := fun index => (src index).normalization.leafWord)
    (leafWordsOriginal := fun index => (src index).normalization.leafWordOriginal)
    (parts := fun index => (src index).radial.parts) (radial := fun index => (src index).radial.radial)
    (tables := fun index => (src index).radial.tables)
    (cellPrograms := fun index => (src index).radial.cellPrograms)
    (cellProgramsOriginal := fun index => (src index).radial.cellProgramsOriginal)
    (cellObservations := fun index => (src index).radial.cellObservations)
    (rowWords := fun index => (src index).radial.rowWords)
    (rowWordsOriginal := fun index => (src index).radial.rowWordsOriginal)
    (rowFolds := fun index => (src index).radial.rowFolds)
    (cells := fun index => (src index).radial.cells)
    (cellsOriginal := fun index => (src index).radial.cellsOriginal)
    (cellFolds := fun index => (src index).radial.cellFolds)
    (canonical := per.canonical) (periodProgram := per.periodProgram)
    (periodOriginal := per.periodOriginal) (periodView := per.periodView)
    (periodOutput := per.periodOutput) (periodGeometric := per.periodGeometric)
    (initials := fun index => (src index).endpoints.initial)
    (terminals := fun index => (src index).endpoints.terminal)
    (initialCompared := fun index => (src index).endpoints.initialCompared)
    (terminalCompared := fun index => (src index).endpoints.terminalCompared)
    (periodCompared := per.periodCompared) (whole := input.word.whole)
    (cellCount := fill.cellCount) (cellMetrics := fun cell => (fill.cells cell).metric.metric)
    (cellPartials := fun cell => (fill.cells cell).metric.partials)
    (cellConnections := fun cell => (fill.cells cell).metric.connection)
    (cellCurvatures := fun cell => (fill.cells cell).metric.curvature)
    (cellParameters := fun cell => (fill.cells cell).metric.parameter)
    (cellDensities := fun cell => (fill.cells cell).metric.density)
    (cellFactors := fun cell => (fill.cells cell).metric.factor)
    (cellScaled := fun cell => (fill.cells cell).metric.scaled)
    (boxes := fun cell => (fill.cells cell).geometry.box)
    (horizontal := fun cell => (fill.cells cell).geometry.horizontal)
    (vertical := fun cell => (fill.cells cell).geometry.vertical)
    (regions := fun cell => (fill.cells cell).geometry.region)
    (regionPartials := fun cell => (fill.cells cell).geometry.regionPartials)
    (families := fun cell => (fill.cells cell).geometry.family)
    (areaScales := fun cell => (fill.cells cell).geometry.areaScale)
    (areaPrograms := fill.sources.areaPrograms) (sidePrograms := fill.sources.sidePrograms)
    (curvatureSources := fill.sources.curvatureSources) (vertexCount := fill.mesh.vertexCount)
    (meshCells := fill.mesh.meshCells) (cellWord := fill.mesh.cellWord)
    (area := fill.mesh.area) (cellCurves := fill.mesh.cellCurves)
    (cellDifferentials := fill.mesh.cellDifferentials) (cellHeads := fill.mesh.cellHeads)
    (cellHeadOriginal := fill.mesh.cellHeadOriginal) (cellViews := fill.mesh.cellViews)
    (cellViewsOriginal := fill.mesh.cellViewsOriginal) (Vertex := fill.walk.Vertex)
    (Step := fill.walk.Step) (Included := fill.walk.Included)
    (start := fill.walk.start) (vertices := fill.walk.vertices)
    (walk := fill.walk.walk) (active := fill.walk.active)
    (labels := al.labels) (walkOriginal := al.walkOriginal)
    (collapsed := fill.incidence.collapsed) (collapsedGeometry := fill.incidence.collapsedGeometry)
    (collapsedAdmitted := fill.incidence.collapsedAdmitted) (pairs := fill.incidence.pairs)
    (incidence := fill.incidence.incidence) (seamOpposite := fill.incidence.seamOpposite)
    (metric := pm.metric) (metricPartials := pm.partials)
    (connectionExpressions := pm.connection) (curvature := pm.curvature)
    (density := pm.density) (factor := pm.factor)
    (scaled := pm.scaled) (cellAdmitted := al.cellAdmitted)
    (sideCurves := fun position => (sd position).curve)
    (sideData := fun position => (sd position).data)
    (accelerations := fun position => (sd position).acceleration)
    (cellPoint := al.cellPoint) (cellTangent := al.cellTangent)
    (points := fun position => (sd position).point)
    (pointOriginal := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.pointOriginal)
    (sideDomains := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.domain)
    (sideNonzero := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.nonzero)
    (metricDomains := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.metricDomain)
    (pointData := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.pointData)
    (partialsRetained := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.partialsRetained)
    (connections := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.connection)
    (differentials := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).metric.differential)
    (sideChanges := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).frame.change)
    (sideFrames := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).frame.frame)
    (sideParameter := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).frame.parameterEq)
    (sidePositions := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).frame.positionEq)
    (sideTangents := fun position unit lower upper =>
      ((sd position).pointAt unit lower upper).frame.tangentEq)
    (intrinsicPrograms := fun position => (sd position).intrinsicProgram)
    (intrinsicAdmitted := fun position => (sd position).intrinsicAdmitted)
    (intrinsicObservations := fun position => (sd position).intrinsicObservation)
    (connectionObservations := al.connectionObservations) (intrinsicWhole := fl.intrinsicWhole)
    (angularSides := fl.angularSides) (connectionWhole := fl.connectionWhole)
    (exteriorWhole := fl.exteriorWhole) (positiveCurvature := ex.positiveCurvature)
    (positiveOriginal := ex.positiveOriginal) (half := ex.half)
    (twiceHalf := ex.twiceHalf) (cornerHeads := ex.cornerHeads)
    (cornerViews := ex.cornerViews) (cornerOriginal := ex.cornerOriginal)
    (cornerWhole := ex.cornerWhole) (excess := ex.excess)
    (excessOriginal := ex.excessOriginal)

/-- Derive one original angular programme's open reading from its retained source, chord and radial-cell data.

The original complete observation, endpoint observations, canonical period
and independently scanned crossing count remain operands. Actual denominator
exclusion and the original finite source admissions derive this local
reading; no endpoint-source or period comparison for the programme is input.
-/
@[noinline] def piece_reading (input : PhysicalInputs parameter) (index : Fin 6) :
    Endpoint.Reading (input.word.sources index).readback.observation.output
      (input.word.sources index).endpoints.initial.fold.1
      (input.word.sources index).endpoints.terminal.fold.1 input.word.period.periodView.1
      (input.geometry.curves index).scan.traversal.crossings := by
  let crv := input.geometry.curves
  let src := input.word.sources index
  let per := input.word.period
  have domain (time : Rational) (inside : (crv index).scan.interval.Contains time) :
      (crv index).image.horizontal.curve.denominatorAt time ≠ 0 := by
    have ends := target_bounds (fun i => (crv i).curve) (fun i => (crv i).ray) (fun i => (crv i).matrix)
      (fun i => (crv i).image) (fun i => (crv i).target) (fun i => (crv i).scan) index
    let held : UnitTime := ⟨time, by
      change (crv index).scan.interval.lower ≤ time ∧ time ≤ (crv index).scan.interval.upper at inside
      rewrite [ends.1, ends.2] at inside
      exact inside⟩
    exact (crv index).image.defined time ((input.geometry.frames index).sourceDefined held)
      ((input.geometry.frames index).matrixDefined held)
  exact src.cover.chords.admitted_reading_ofObservations input.geometry.reference.positive
    src.readback.coverScan src.readback.coverInterval src.readback.coverOriginal (crv index).scan domain
    (by decide : (0 : Rational) < 1) src.readback.rootPartials src.readback.rootPartialsOriginal
    src.readback.rawOriginal src.readback.program src.readback.admitted src.readback.observation
    (fun leaf => (src.leaves leaf).observation) (fun leaf => (src.leaves leaf).chordProgram)
    (fun leaf => (src.leaves leaf).chordAdmitted) (fun leaf => (src.leaves leaf).chordObservation)
    (fun leaf side => ((src.leaves leaf).sides side).partials)
    (fun leaf side => ((src.leaves leaf).sides side).partialsOriginal)
    (fun leaf side => ((src.leaves leaf).sides side).pivot)
    (fun leaf side => ((src.leaves leaf).sides side).transverse)
    (fun leaf side => ((src.leaves leaf).sides side).pivotDerivative)
    (fun leaf side => ((src.leaves leaf).sides side).transverseDerivative)
    (fun leaf side => ((src.leaves leaf).sides side).pivotOriginal)
    (fun leaf side => ((src.leaves leaf).sides side).transverseOriginal)
    (fun leaf side => ((src.leaves leaf).sides side).pivotDerivativeOriginal)
    (fun leaf side => ((src.leaves leaf).sides side).transverseDerivativeOriginal)
    (fun leaf side => ((src.leaves leaf).sides side).values)
    (fun leaf => (src.leaves leaf).radius) (fun leaf => (src.leaves leaf).factor)
    (fun leaf => (src.leaves leaf).radiusOriginal) (fun leaf => (src.leaves leaf).factorOriginal)
    (fun leaf => (src.leaves leaf).common) (fun leaf => (src.leaves leaf).commonAdmitted)
    src.normalization.positions src.normalization.positionsOriginal src.normalization.leafFold
    src.normalization.chordFold per.reciprocal per.reciprocalOriginal src.normalization.normalized
    src.normalization.occurrences src.normalization.inventory src.normalization.normalizedOriginal
    src.normalization.leafWord src.normalization.leafWordOriginal src.radial.parts src.radial.radial
    src.radial.tables src.radial.cellPrograms src.radial.cellProgramsOriginal src.radial.cellObservations
    src.radial.rowWords src.radial.rowWordsOriginal src.radial.rowFolds src.radial.cells
    src.radial.cellsOriginal src.radial.cellFolds per.canonical per.periodProgram per.periodOriginal
    per.periodView per.periodOutput per.periodGeometric src.endpoints.initial src.endpoints.terminal
    src.endpoints.initialCompared src.endpoints.terminalCompared per.periodCompared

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
  Scaled.Sources.SameChartArea input.filling.sources.curvatureSources input.physicalMetric.scaled

namespace SameChartArea

/-- Construct the original face-specialized area view from the same supplied fields. -/
abbrev mk {input : PhysicalInputs parameter}
    (parameters : ∀ cell, (input.filling.cells cell).metric.parameter = parameter)
    (xx : ∀ cell, (input.filling.cells cell).metric.metric.xx.Identity input.physicalMetric.metric.xx)
    (xy : ∀ cell, (input.filling.cells cell).metric.metric.xy.Identity input.physicalMetric.metric.xy)
    (yy : ∀ cell, (input.filling.cells cell).metric.metric.yy.Identity input.physicalMetric.metric.yy)
    (regionDefined : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      (input.filling.cells cell).geometry.region.Defined ⟨point.re, point.im⟩)
    (cellAdmitted : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      (input.filling.cells cell).metric.metric.Admitted
        ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩))
    (faceAdmitted : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      input.physicalMetric.metric.Admitted
        ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩))
    (cellValues : ∀ cell (point : Canonical)
      (inside : (input.filling.cells cell).geometry.box.Contains point),
      Metric.Curvature.Values (input.filling.cells cell).metric.connection
        ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)
        (cellAdmitted cell point inside))
    (faceValues : ∀ cell (point : Canonical)
      (inside : (input.filling.cells cell).geometry.box.Contains point),
      Metric.Curvature.Values input.physicalMetric.connection
        ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)
        (faceAdmitted cell point inside))
    (cellDefined : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      (input.filling.cells cell).metric.density.Defined
        (Point.environment ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)))
    (faceDefined : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      input.physicalMetric.density.Defined
        (Point.environment ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)))
    (cellPositive : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      0 < (input.filling.cells cell).metric.density.eval
        (Point.environment ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)))
    (facePositive : ∀ cell (point : Canonical), (input.filling.cells cell).geometry.box.Contains point →
      0 < input.physicalMetric.density.eval
        (Point.environment ((input.filling.cells cell).geometry.region.eval ⟨point.re, point.im⟩)))
    : SameChartArea input :=
  ⟨parameters, fun cell => ⟨xx cell, xy cell, yy cell⟩,
    fun cell point inside => ⟨regionDefined cell point inside, cellAdmitted cell point inside,
      faceAdmitted cell point inside, cellValues cell point inside, faceValues cell point inside⟩,
    fun cell point inside => ⟨cellDefined cell point inside, faceDefined cell point inside,
      cellPositive cell point inside, facePositive cell point inside⟩⟩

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
    {canonical : Diamond.Source parameter} (canonicalOriginal : canonical = input.word.period.canonical)
    {word : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison word canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical
      (Lifted.positiveTurn canonical.positive
        (input.geometry.curves (exterior position)).scan.traversal.initial.direction)
      comparison outputs period denominator)
    (product : TurnObservation canonical
      (Lifted.compose
        (Lifted.positiveTurn canonical.positive
          (input.geometry.curves (exterior position)).scan.traversal.initial.direction)
        (input.geometry.curves (exterior position)).scan.traversal.turn)
      comparison outputs period denominator)
    (firstCompared : NamedEquivalent first.endpoint.1.name (PeriodMatrix.geometricNamed first.endpoint.2).name)
    (productCompared : NamedEquivalent product.endpoint.1.name
      (PeriodMatrix.geometricNamed product.endpoint.2).name) :
    Endpoint.Reading (input.word.sources (exterior position)).readback.observation.output
      first.endpoint.1 product.endpoint.1 period.1
      (input.geometry.curves (exterior position)).scan.traversal.crossings := by
  cases canonicalOriginal
  have samePeriod : period = input.word.period.periodView := Prod.ext
    ((first.period_output_eq.trans comparison.target_eq).trans input.word.period.periodOutput.symm)
    (first.period_geometric_eq.trans input.word.period.periodGeometric.symm)
  cases samePeriod
  let per := input.word.period
  let extScan := (input.geometry.curves (exterior position)).scan
  let extSrc := input.word.sources (exterior position)
  let initial := first.endpointObservation
  let terminal := product.endpointObservation
  have initialFold := (TurnObservation.endpointObservation_readback first).2.2.2
  have terminalFold := (TurnObservation.endpointObservation_readback product).2.2.2
  have initialGeometry : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) initialFold) firstCompared
  have terminalGeometry : NamedEquivalent terminal.fold.1.name
      (PeriodMatrix.geometricNamed terminal.fold.2).name :=
    Eq.mpr (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent retained.1.name (PeriodMatrix.geometricNamed retained.2).name) terminalFold) productCompared
  have endpoint : (Lifted.compose
      (Lifted.positiveTurn per.canonical.positive extScan.traversal.initial.direction)
      extScan.traversal.turn).direction = extScan.traversal.terminal.direction := by
    have actual := congrArg Lifted.direction extScan.traversal.initial_compose_turn
    change (Lifted.compose (Lifted.positiveTurn per.canonical.positive extScan.traversal.initial.direction)
      extScan.traversal.turn).direction =
        Direction.multiply extScan.traversal.positive extScan.traversal.terminal.direction Direction.one at actual
    exact actual.trans (Direction.multiply_one extScan.traversal.positive _)
  have before := Endpoint.Observation.equivalent_ofComparisons per.canonical per.periodProgram
    per.periodOriginal per.periodView per.periodGeometric _ _ rfl
    extSrc.endpoints.initial initial extSrc.endpoints.initialCompared initialGeometry
  have after := Endpoint.Observation.equivalent_ofComparisons per.canonical per.periodProgram
    per.periodOriginal per.periodView per.periodGeometric _ _ endpoint.symm
    extSrc.endpoints.terminal terminal extSrc.endpoints.terminalCompared terminalGeometry
  have initialCompared : NamedEquivalent extSrc.endpoints.initial.fold.1.name first.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent extSrc.endpoints.initial.fold.1.name retained.1.name) initialFold) before
  have terminalCompared : NamedEquivalent extSrc.endpoints.terminal.fold.1.name product.endpoint.1.name :=
    Eq.mp (congrArg (fun retained : CoherentNamed × GeometricApproximation =>
      NamedEquivalent extSrc.endpoints.terminal.fold.1.name retained.1.name) terminalFold) after
  exact Endpoint.Reading.reanchor extSrc.readback.observation.output
    extSrc.endpoints.initial.fold.1 extSrc.endpoints.terminal.fold.1
    first.endpoint.1 product.endpoint.1 per.periodView.1 extScan.traversal.crossings
    (input.piece_reading (exterior position)) initialCompared terminalCompared

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

end
