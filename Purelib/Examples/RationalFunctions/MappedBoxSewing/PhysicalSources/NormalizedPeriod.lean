module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized

import Purelib.Data.Int.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.PhysicalSources.Normalized.Period

open Purelib.Data
open Traces.Sources.Chords
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Chain
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Jacobian.Boundary.PhysicalSources.Normalized

/-- The actual final raw side point is the same retained initial corner point. -/
private theorem side_corner_meets (side : Fin 4) : (sides.get side).traversal.terminal.direction =
    (corners.get side).traversal.initial.direction := by
  have last : (sides.get side).interval.upper = 1 :=
    congrArg Rat.Interval.Bounds.upper (side_interval side)
  have first : (corners.get side).interval.lower = 0 :=
    congrArg Rat.Interval.Bounds.lower (corner_interval side)
  exact (PhysicalSources.Side.prepared side).sample_direction_eq_of_point_eq
    (PhysicalSources.Affine.prepared side) 1 _ _
    (sides.get side).traversal.terminal (corners.get side).traversal.initial
    (Line.segment_defined _ _ _) (Line.segment_defined _ _ _) (by
      rewrite [last, first, (Line.segment_endpoints _ _).2, (Line.segment_endpoints _ _).1,
        PhysicalSources.Side.endpoints_original]
      rfl)
/-- The actual retained predecessor operation reverses the same four-side successor at every occurrence. -/
private theorem previous_following (side : Fin 4) :
    PhysicalSources.Side.previous (Anchors.Sewing.following side) = side := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases side with rfl | rfl | rfl | rfl
  all_goals decide
/-- The actual corner's final ray is the next retained physical side's initial ray. -/
private theorem corner_side_meets (side : Fin 4) : (corners.get side).traversal.terminal.direction =
    (sides.get (Anchors.Sewing.following side)).traversal.initial.direction := by
  have last : (corners.get side).interval.upper = 1 :=
    congrArg Rat.Interval.Bounds.upper (corner_interval side)
  have first : (sides.get (Anchors.Sewing.following side)).interval.lower = 0 :=
    congrArg Rat.Interval.Bounds.lower
      (side_interval (Anchors.Sewing.following side))
  exact (PhysicalSources.Affine.prepared side).sample_direction_eq_of_point_eq
    (PhysicalSources.Side.prepared (Anchors.Sewing.following side)) 1 _ _
    (corners.get side).traversal.terminal
    (sides.get (Anchors.Sewing.following side)).traversal.initial
    (Line.segment_defined _ _ _) (Line.segment_defined _ _ _) (by
      rewrite [last, first, (Line.segment_endpoints _ _).2, (Line.segment_endpoints _ _).1,
        PhysicalSources.Side.endpoints_original, previous_following]
      rfl)
/-- Read the actual raw-line scanner's retained initial direction at each original signed occurrence. -/
@[expose] public def initial (item : Bool × Fin 4) : Direction (1 : Rational) :=
  Bool.casesOn item.1 (sides.get item.2).traversal.initial.direction
    (corners.get item.2).traversal.initial.direction
/-- Read the same original raw affine-line scan's full signed turn at each physical occurrence. -/
@[expose] public def turns (item : Bool × Fin 4) : Lifted (1 : Rational) :=
  Bool.casesOn item.1 (sides.get item.2).traversal.turn (corners.get item.2).traversal.turn
/-- Read only the already retained normalized segment pointer at its same original occurrence. -/
@[expose] public def segment (item : Bool × Fin 4) : Segment (initial item) (turns item) :=
  Bool.casesOn (motive := fun kind => Segment (initial (kind, item.2)) (turns (kind, item.2)))
    item.1 (sideSegments.get item.2) (cornerSegments.get item.2)
/-- Read only the same original normalized segment's complete admitted radial source tuple. -/
@[expose] public def supplied (item : Bool × Fin 4) : Segment.Sources (segment item) :=
  Bool.casesOn (motive := fun kind => Segment.Sources (segment (kind, item.2)))
    item.1 (sideSources.get item.2) (cornerSources.get item.2)
/-- Actual affine endpoint incidence identifies each cached normalized product with its true next initial ray. -/
public theorem meets (item : Bool × Fin 4) : (segment item).product = initial (Connectors.successor item) := by
  rcases item with ⟨kind, side⟩
  cases kind
  · exact (side_product side).trans (side_corner_meets side)
  · exact (corner_product side).trans (corner_side_meets side)
/-- The original alternating physical occurrence word has genuine closed normalized endpoint incidence. -/
public theorem path : PathBoundary.PathEndpoints initial (fun item => (segment item).product)
    Connectors.word (initial (false, 0)) (initial (false, 0)) := by
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 0)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 0)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 1)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 1)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 2)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 2)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 3)).symm ?_)
  refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 3)).symm ?_)
  exact .nil (initial (false, 0))
/-- Construct the original finite realization from the same eight supplied segments and actual closed incidence. -/
@[expose]
public def original : Realization (by decide : (0 : Rational) < 1) turns (initial (false, 0)) Connectors.word :=
  Realization.ofSegments (by decide) turns initial segment Connectors.word path
/-- The same eight-segment realization has its genuine retained initial ray as its terminal ray. -/
public theorem closed : original.terminal = initial (false, 0) :=
  Realization.ofSegments_terminal (by decide) turns initial segment Connectors.word path
/-- Adopt the existing radial source tuples into only the original finite realization's source spine. -/
@[expose] public def sourceSpine : Realization.Sources original :=
  Realization.Sources.ofSegments (by decide) turns initial segment supplied Connectors.word path
/-- Materialize only the missing fourteen typed source tables and complete folds on that same saved radial bank. -/
@[expose] public def observation : Realization.Sources.Observation original sourceSpine 8 (by decide) :=
  Realization.Sources.Observation.prepare original sourceSpine 8 (by decide)
/-- The actual raw-line turns retain the whole Euler lift proved by independent surface geometry. -/
public theorem full_turn : Lifted.sum (by decide) turns Connectors.word =
    Lifted.integerTurns (by decide) Quadrilateral.disk.eulerCharacteristic := by
  have actual := Lifted.sum_congr (by decide) Connectors.word turns
    (fun item : Bool × Fin 4 => ((Connectors.whole item.1 item.2).comparisons.get 1).traversal.turn)
    (fun item _ => by
      rcases item with ⟨kind, side⟩
      cases kind
      · exact (side_readings side).2.1.symm
      · exact (corner_readings side).2.1.symm)
  exact actual.trans SurfaceReference.physical_euler_turn
/-- The same independently scanned eight-segment path reads the independently constructed Euler integer. -/
public theorem euler_count : original.chain.crossings = Quadrilateral.disk.eulerCharacteristic := by
  have counts := congrArg Lifted.winding original.chain.initial_compose_turn
  rewrite [original.chain_turn, full_turn] at counts
  change 0 + Quadrilateral.disk.eulerCharacteristic +
      Direction.carry (by decide) original.chain.initialDirection Direction.one =
    0 + original.chain.crossings + Direction.carry (by decide) original.chain.terminalDirection Direction.one at counts
  rewrite [Direction.carry_one_right, Direction.carry_one_right] at counts
  omega0
/-- Construct one missing genuine complete endpoint observation on the existing shared quarter and period bank. -/
@[expose] public def anchor := Endpoint.Observation.prepare Anchors.canonical
  Anchors.canonicalFolds Anchors.canonicalHeads
  Anchors.canonicalHead_original (initial (false, 0))
/-- Actual geometric closure transports the same complete anchor rather than constructing a second endpoint bank. -/
@[expose] public def terminalAnchor : Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds original.terminal := anchor.cast closed.symm
/-- The terminal view retains the original complete saved anchor fold. -/
private theorem terminal_fold : terminalAnchor.fold = anchor.fold := Endpoint.Observation.cast_fold closed.symm anchor
/-- The same saved normalized radial sources have their genuine independent Euler reading on one shared anchor. -/
private def anchored_reading : Endpoint.Reading observation.summary.folds.1 anchor.fold.1 anchor.fold.1
    Anchors.canonicalFolds.1 Quadrilateral.disk.eulerCharacteristic :=
  observation.reading_ofFolds Anchors.canonical
    Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original
    anchor terminalAnchor observation.summary.folds.1 anchor.fold.1 anchor.fold.1
    Quadrilateral.disk.eulerCharacteristic rfl rfl (congrArg Prod.fst terminal_fold)
    (observation.crossings_eq.trans euler_count)
/-- The same normalized physical8 radial source fold has the genuine Euler multiple of its shared canonical period.

Actual geometric closure supplies one complete anchor in both endpoint
positions. Original scalar negation and addition cancel that very saved
residual. The eight physical whole-program outputs remain distinct until
their genuine weighted source comparison is constructed.
-/
public def radial_period_reading : NamedEquivalent observation.summary.folds.1.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Quadrilateral.disk.eulerCharacteristic : Canonical)) Anchors.canonicalFolds.1).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact
    (Quadrilateral.disk.eulerCharacteristic : Canonical)) Anchors.canonicalFolds.1
  have residual := Congruence.coherentAdd_respects
    (CoherentNamed.add anchor.fold.1 (CoherentNamed.neg anchor.fold.1)) (CoherentNamed.Coherence.exact 0)
    multiple multiple (Neg.coherentAdd_neg_right anchor.fold.1) (NamedEquivalent.refl multiple.name)
  exact anchored_reading.trans (residual.trans (Add.coherentAdd_zero_left multiple))

end Jacobian.Boundary.PhysicalSources.Normalized.Period

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
