module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScansFrameComparison
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersFrameComparison

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeSourceSewing

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Chain
open Purelib.Topology.Surface.Triangulation
open Traces.Sources.Chords.Anchors

namespace Jacobian.Boundary.PhysicalSources.Relative.SourceSewing

/-- Genuine triangular geometry identifies the original eight-source count with the independent native corner fold.

The original side comparisons use their real positive clearing squares.
Each non-axis corner uses its complete frame-to-base action and both
endpoint branch carries. No numerical source count or frame-charge
vanishing is a premise of this ordered occurrence identification.
-/
private theorem source_count_reference : sourceCount =
    ((Jacobian.Cycle.word.map fun side => (referenceScans.get side).traversal.crossings).foldl Int.add 0) := by
  have sides (side : Fin 4) : (Scans.scans.get side).traversal.crossings = 0 :=
    (Scans.frame_readings side).1.trans (base_side_crossings side)
  have corners (side : Fin 4) := (Corners.frame_reference_readings side).1
  change ((Scans.scans.get 0).traversal.crossings + (Corners.scans.get 0).traversal.crossings) +
    (((Scans.scans.get 1).traversal.crossings + (Corners.scans.get 1).traversal.crossings) +
      (((Scans.scans.get 2).traversal.crossings + (Corners.scans.get 2).traversal.crossings) +
        ((Scans.scans.get 3).traversal.crossings + (Corners.scans.get 3).traversal.crossings))) =
    0 + (referenceScans.get 0).traversal.crossings + (referenceScans.get 1).traversal.crossings +
      (referenceScans.get 2).traversal.crossings + (referenceScans.get 3).traversal.crossings
  have block (side : Fin 4) :
      (Scans.scans.get side).traversal.crossings + (Corners.scans.get side).traversal.crossings =
        (referenceScans.get side).traversal.crossings :=
    (congrArg₂ Int.add (sides side) (corners side)).trans (Purelib.Data.Int.Arithmetic.zero_add _)
  have total := congrArg₂ Int.add (block 0)
    (congrArg₂ Int.add (block 1) (congrArg₂ Int.add (block 2) (block 3)))
  have associate (a b c d : Int) : a + (b + (c + d)) = 0 + a + b + c + d := by omega0
  exact total.trans (associate _ _ _ _)

/-- Actual consecutive base-Jacobian corner connectors meet at the same retained native endpoint direction. -/
private theorem reference_phase_meets (side : Fin 4) :
    (referenceScans.get side).traversal.terminal.direction =
      (referenceScans.get (Sewing.following side)).traversal.initial.direction := by
  apply Sample.direction_eq_of_source_eq
  have terminal := congrArg Interval.Bounds.upper (reference_interval side)
  have initial := congrArg Interval.Bounds.lower (reference_interval (Sewing.following side))
  apply (congrArg (fun time => Turn.Path.value (referenceEdges.get side) 1 time) terminal).trans
  apply Eq.trans ?_ (congrArg (fun time => Turn.Path.value (referenceEdges.get (Sewing.following side)) 1 time)
    initial).symm
  rewrite [reference_value, reference_value]
  apply Pair.ext <;> dsimp only <;> ring1

/-- The same original native reference cycle closes by genuine adjacent corner endpoint geometry. -/
private theorem reference_turn_reading :
    Lifted.sum (by decide) (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Jacobian.Cycle.word =
      Lifted.integerTurns (by decide)
        ((Jacobian.Cycle.word.map fun side => (referenceScans.get side).traversal.crossings).foldl Int.add 0) := by
  let first := fun side => (referenceScans.get side).traversal.initial.direction
  let last := fun side => (referenceScans.get side).traversal.terminal.direction
  have path : PathBoundary.PathEndpoints first last Jacobian.Cycle.word (first 0) (first 0) := by
    refine .cons (PathBoundary.PathEndpoints.castStart (reference_phase_meets 0).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (reference_phase_meets 1).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (reference_phase_meets 2).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (reference_phase_meets 3).symm ?_)
    exact .nil (first 0)
  exact Lifted.compose_left_cancel (Lifted.positiveTurn (by decide) (first 0)) _ _
    (Comparison.sum_initial_compose_turn referenceScans.get (by decide) Jacobian.Cycle.word path)

/-- The original closed eight-source word has the same full lift as its independently scanned native corner cycle.

Both actual sample endpoint inventories are telescoped before the full
turns are compared. The original raw normalization and every original
scan are retained; equality of projected directions alone is not used.
-/
private theorem source_frame_native_turn :
    let positive : (0 : Rational) < 1 := by decide
    let sourceEdges : Bool × Fin 4 → PolynomialEdge := fun item =>
      Bool.casesOn item.1 (retained.get item.2).preparation.edge (Corners.preparations.get item.2).edge
    let sourceComparisons : (item : Bool × Fin 4) → Comparison (sourceEdges item) 1 := fun item =>
      Bool.casesOn (motive := fun kind => Comparison (sourceEdges (kind, item.2)) 1)
        item.1 (Scans.scans.get item.2) (Corners.scans.get item.2)
    Lifted.sum positive (fun item => (sourceComparisons item).traversal.turn) Connectors.word =
      Lifted.sum positive (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Jacobian.Cycle.word := by
  exact source_turn_reading.trans
    ((congrArg (Lifted.integerTurns (by decide)) source_count_reference).trans reference_turn_reading.symm)

/-- The actual closed source-frame count equals the original independently constructed geometric Euler reading. -/
private theorem source_frame_count_euler : sourceCount = Quadrilateral.disk.eulerCharacteristic := by
  have geometry := reference_turn_reading.symm.trans
    (SurfaceReference.exterior_reference_turn.trans
      (SurfaceReference.euler_turn.trans
        (congrArg (Lifted.integerTurns SurfaceReference.common.positive) Quadrilateral.euler.symm)))
  exact source_count_reference.trans (congrArg (fun turn : Lifted (1 : Rational) => turn.winding) geometry)

/-- The original outer Trace count vanishes after genuine source/native geometry and the independent Euler reading. -/
private theorem outer_frame_count_from_triangular : Sewing.signedCount = 0 := by
  have exactBalance := geometric_integer_balance.trans Normalized.Period.euler_count
  have actualSource := source_frame_count_euler
  omega0

end Jacobian.Boundary.PhysicalSources.Relative.SourceSewing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
