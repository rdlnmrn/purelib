module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeOutput
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativePhysicalComparison

import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Algebra.Ring.IntCast
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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
namespace Jacobian.Boundary.PhysicalSources.Relative.SourceSewing

open Purelib.Approximation
open Purelib.Geometry.Rational.Plane.Turn
open Traces.Sources.Chords
open Traces.Sources.Chords.Anchors
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Algebra.Ring
open Purelib.Topology.Surface.Triangulation

/-- The actual Relative side scans have zero cut crossings by their whole coordinate geometry. -/
private theorem side_crossings (side : Fin 4) : (Scans.scans.get side).traversal.crossings = 0 := by
  apply (Scans.crossings side).trans
  rcases side_cases side with rfl | rfl | rfl | rfl
  · apply (Scans.lineScans.get 0).traversal.crossings_eq.trans
    apply Path.Cover.crossings_of_imaginary_nonnegative
    intro time inside
    rewrite [Scans.line_imaginary]
    change (0 : Rational) ≤ 0 + time * (0 - 0)
    exact (Basic.le_refl 0).trans_eq (by ring1)
  · apply (Scans.lineScans.get 1).traversal.crossings_eq.trans
    apply Path.Cover.crossings_of_imaginary_nonnegative
    intro time inside
    rewrite [Scans.line_imaginary]
    change (0 : Rational) ≤ 1 + time * (1 - 1)
    exact (by decide : (0 : Rational) ≤ 1).trans_eq (by ring1)
  · have reading := (Scans.lineScans.get 2).traversal.cover.prefix_difference_of_real_nonpositive
      0 1
      (by rewrite [Scans.line_scan_interval]; exact ⟨by decide, by decide⟩)
      (by rewrite [Scans.line_scan_interval]; exact ⟨by decide, by decide⟩) (by decide)
      (fun time _ _ => by
        rewrite [Scans.line_real]
        change (-1 : Rational) + time * (-1 - -1) ≤ 0
        exact (show (-1 : Rational) + time * (-1 - -1) = -1 by ring1).trans_le (by decide))
    have zero := (Scans.lineScans.get 2).traversal.cover.prefix_lower
    have whole := (Scans.lineScans.get 2).traversal.cover.prefix_upper
    have lowerTime := congrArg Interval.Bounds.lower (Scans.line_scan_interval 2)
    have upperTime := congrArg Interval.Bounds.upper (Scans.line_scan_interval 2)
    rewrite [lowerTime] at zero
    rewrite [upperTime] at whole
    rewrite [zero, whole] at reading
    have retained := (Scans.lineScans.get 2).traversal.crossings_eq
    omega0
  · have reading := (Scans.lineScans.get 3).traversal.cover.prefix_difference_of_real_nonpositive
      0 1
      (by rewrite [Scans.line_scan_interval]; exact ⟨by decide, by decide⟩)
      (by rewrite [Scans.line_scan_interval]; exact ⟨by decide, by decide⟩) (by decide)
      (fun time _ upper => by
        rewrite [Scans.line_real]
        change (-1 : Rational) + time * (0 - -1) ≤ 0
        exact (show (-1 : Rational) + time * (0 - -1) = time - 1 by ring1).trans_le
          (Boundary.sub_nonpositive_iff.mpr upper))
    have zero := (Scans.lineScans.get 3).traversal.cover.prefix_lower
    have whole := (Scans.lineScans.get 3).traversal.cover.prefix_upper
    have lowerTime := congrArg Interval.Bounds.lower (Scans.line_scan_interval 3)
    have upperTime := congrArg Interval.Bounds.upper (Scans.line_scan_interval 3)
    rewrite [lowerTime] at zero
    rewrite [upperTime] at whole
    rewrite [zero, whole] at reading
    have retained := (Scans.lineScans.get 3).traversal.crossings_eq
    omega0

/-- Original corner polynomial readbacks retain the same actual source-frame endpoint tables. -/
private theorem corner_real (side : Fin 4) (time : Rational) :
    (Corners.preparations.get side).edge.realPart.eval time =
      (Corners.startValues.get side).re +
        time * ((Corners.finishValues.get side).re - (Corners.startValues.get side).re) := by
  rewrite [Corners.edge_real, Corners.start_value, Corners.finish_value]
  rfl

/-- Both actual corner coordinate banks preserve their retained source-frame ray endpoints. -/
private theorem corner_imaginary (side : Fin 4) (time : Rational) :
    (Corners.preparations.get side).edge.imagPart.eval time =
      (Corners.startValues.get side).im +
        time * ((Corners.finishValues.get side).im - (Corners.startValues.get side).im) := by
  rewrite [Corners.edge_imaginary, Corners.start_value, Corners.finish_value]
  rfl

/-- Read the signed corner cut inventory in the original cyclic source-frame order. -/
private def cornerCounts : VectorData Int 4 := .cons 0 (.cons 0 (.cons 0 (.cons 1 .nil)))

/-- Retained corner scans derive their signed counts from whole coordinate geometry and the included cut. -/
private theorem corner_crossings (side : Fin 4) :
    (Corners.scans.get side).traversal.crossings = cornerCounts.get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · apply (Corners.scans.get 0).traversal.crossings_eq.trans
    apply Path.Cover.crossings_of_imaginary_nonnegative
    intro time inside
    have lower : 0 ≤ time := Eq.ndrec
      (motive := fun interval : Interval.Bounds => interval.Contains time) inside
      (Corners.scan_interval 0) |>.1
    rewrite [corner_imaginary]
    change (0 : Rational) ≤ 0 + time * (4 - 0)
    exact (Arithmetic.mul_nonneg_direct lower (by decide : (0 : Rational) ≤ 4)).trans_eq (by ring1)
  · apply (Corners.scans.get 1).traversal.crossings_eq.trans
    apply Path.Cover.crossings_of_imaginary_nonnegative
    intro time inside
    have upper : time ≤ 1 := Eq.ndrec
      (motive := fun interval : Interval.Bounds => interval.Contains time) inside
      (Corners.scan_interval 1) |>.2
    rewrite [corner_imaginary]
    change (0 : Rational) ≤ 8 + time * (0 - 8)
    exact (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
      (Arithmetic.sub_nonneg_direct upper)).trans_eq (by ring1)
  · have reading := (Corners.scans.get 2).traversal.cover.prefix_difference_of_real_nonpositive
      0 1
      (by rewrite [Corners.scan_interval]; exact ⟨by decide, by decide⟩)
      (by rewrite [Corners.scan_interval]; exact ⟨by decide, by decide⟩) (by decide)
      (fun time _ _ => by
        rewrite [corner_real]
        change (-4 : Rational) + time * (-4 - -4) ≤ 0
        exact (show (-4 : Rational) + time * (-4 - -4) = -4 by ring1).trans_le (by decide))
    have zero := (Corners.scans.get 2).traversal.cover.prefix_lower
    have whole := (Corners.scans.get 2).traversal.cover.prefix_upper
    have lowerTime := congrArg Interval.Bounds.lower (Corners.scan_interval 2)
    have upperTime := congrArg Interval.Bounds.upper (Corners.scan_interval 2)
    rewrite [lowerTime] at zero
    rewrite [upperTime] at whole
    rewrite [zero, whole] at reading
    have retained := (Corners.scans.get 2).traversal.crossings_eq
    change (Corners.scans.get 2).traversal.crossings = 0
    omega0
  · have reading := (Corners.scans.get 3).traversal.cover.prefix_difference_of_real_nonnegative
      0 1
      (by rewrite [Corners.scan_interval]; exact ⟨by decide, by decide⟩)
      (by rewrite [Corners.scan_interval]; exact ⟨by decide, by decide⟩) (by decide)
      (fun time lower _ => by
        rewrite [corner_real]
        change (0 : Rational) ≤ 0 + time * (1 - 0)
        exact lower.trans_eq (by ring1))
    rewrite [corner_imaginary 3 0, corner_imaginary 3 1] at reading
    have numeric : Purelib.Data.Sign.Pair.Cut.lowerIndicator (Purelib.Data.Sign.ofCoordinate
        ((Corners.startValues.get 3).im + 0 * ((Corners.finishValues.get 3).im - (Corners.startValues.get 3).im))) -
        Purelib.Data.Sign.Pair.Cut.lowerIndicator (Purelib.Data.Sign.ofCoordinate
        ((Corners.startValues.get 3).im +
          1 * ((Corners.finishValues.get 3).im - (Corners.startValues.get 3).im))) = 1 := by decide
    rewrite [numeric] at reading
    have zero := (Corners.scans.get 3).traversal.cover.prefix_lower
    have whole := (Corners.scans.get 3).traversal.cover.prefix_upper
    have lowerTime := congrArg Interval.Bounds.lower (Corners.scan_interval 3)
    have upperTime := congrArg Interval.Bounds.upper (Corners.scan_interval 3)
    rewrite [lowerTime] at zero
    rewrite [upperTime] at whole
    rewrite [zero, whole] at reading
    have retained := (Corners.scans.get 3).traversal.crossings_eq
    change (Corners.scans.get 3).traversal.crossings = 1
    omega0

/-- Read the same original physical-side output without executing its source factory. -/
private def sideHead (side : Fin 4) : CoherentNamed := Normalized.Output.physicalHead false side

/-- Read the same already retained physical-corner output. -/
private def cornerHead (side : Fin 4) : CoherentNamed := Normalized.Output.physicalHead true side

/-- The first source-frame anchor remains the complete original Relative endpoint fold. -/
private def first (side : Fin 4) : CoherentNamed := (Scans.firstAnchors.get side).fold.1

/-- The middle source-frame anchor remains the complete original Relative terminal fold. -/
private def middle (side : Fin 4) : CoherentNamed := (Scans.lastAnchor side).fold.1

/-- The complete signed side/corner coefficient reads both independent original traversals. -/
@[expose] public def blockCount (side : Fin 4) : Int :=
  (Scans.scans.get side).traversal.crossings + (Corners.scans.get side).traversal.crossings

/-- Read the actual consecutive two-anchor period expression for the same retained side and following corner. -/
private def blockValue (side : Fin 4) : CoherentNamed :=
  CoherentNamed.add (subtractName (first (Sewing.following.get side)) (first side))
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (blockCount side : Canonical)) Anchors.canonicalFolds.1)

/-- The following corner reading retains both genuine adjacent source-frame anchors and its own count. -/
private def cornerValue (side : Fin 4) : CoherentNamed :=
  CoherentNamed.add (subtractName (first (Sewing.following.get side)) (middle side))
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((Corners.scans.get side).traversal.crossings : Canonical))
      Anchors.canonicalFolds.1)

/-- The existing physical-side controller is read at its same scalar heads and complete anchors. -/
private def side_input (side : Fin 4) : NamedEquivalent (sideHead side).name
    (CoherentNamed.add (angularObservations.get side) (Output.relativeValue side)).name :=
  Output.physical_side_reading side

/-- The existing physical-corner controller is read at its same actual output and adjacent scalar anchors. -/
private def corner_input (side : Fin 4) : NamedEquivalent (cornerHead side).name (cornerValue side).name :=
  Corners.Output.source_reading side

/-- Original endpoint arithmetic cancels only the same supplied middle anchor and retains both signed counts. -/
private def block_anchors (side : Fin 4) : NamedEquivalent
    (CoherentNamed.add (Output.relativeValue side) (cornerValue side)).name (blockValue side).name := by
  let sum := ((Scans.scans.get side).traversal.crossings : Canonical) +
    ((Corners.scans.get side).traversal.crossings : Canonical)
  have joined : NamedEquivalent
      (CoherentNamed.add (Output.relativeValue side) (cornerValue side)).name
      (CoherentNamed.add (subtractName (first (Sewing.following.get side)) (first side))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact sum) Anchors.canonicalFolds.1)).name :=
    Endpoint.joinedAnchored (first side) (middle side) (first (Sewing.following.get side))
      Anchors.canonicalFolds.1 ((Scans.scans.get side).traversal.crossings : Canonical)
      ((Corners.scans.get side).traversal.crossings : Canonical)
  have scalar : (blockCount side : Canonical) = sum := IntCast.add _ _
  exact Eq.ndrec (motive := fun value : Canonical => NamedEquivalent
    (CoherentNamed.add (Output.relativeValue side) (cornerValue side)).name
    (CoherentNamed.add (subtractName (first (Sewing.following.get side)) (first side))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact value) Anchors.canonicalFolds.1)).name) joined scalar.symm

/-- Both supplied local output controllers derive the retained frame term plus the anchored pair reading. -/
private def blockCompared (side : Fin 4) : NamedEquivalent
    (CoherentNamed.add (sideHead side) (cornerHead side)).name
    (CoherentNamed.add (angularObservations.get side) (blockValue side)).name :=
  (Congruence.coherentAdd_respects (sideHead side)
    (CoherentNamed.add (angularObservations.get side) (Output.relativeValue side))
    (cornerHead side) (cornerValue side) (side_input side) (corner_input side)).trans
      ((Add.coherentAdd_assoc (angularObservations.get side) (Output.relativeValue side) (cornerValue side)).trans
        (Congruence.coherentAdd_respects (angularObservations.get side) (angularObservations.get side)
          (CoherentNamed.add (Output.relativeValue side) (cornerValue side)) (blockValue side)
          (NamedEquivalent.refl (angularObservations.get side).name) (block_anchors side)))

/-- The exact original pair container retains both observation payloads and their completed local controller. -/
private def Block (side : Fin 4) : Type 1 :=
  (RefinementProgram.Observation
      (PhysicalSources.source false side).program ×
    RefinementProgram.Observation
      (PhysicalSources.source true side).program) ×
    NamedEquivalent (CoherentNamed.add (sideHead side) (cornerHead side)).name
      (CoherentNamed.add (angularObservations.get side) (blockValue side)).name

/-- Each row adopts the SAME two original observation objects and evaluates only its missing completed controller. -/
private def blockRow (side : Fin 4) : Block side :=
  ((physicalObservations.get side, (Corners.Output.sourceReadings.get side).1), blockCompared side)

/-- Retain all actual two-occurrence rows once outside every source or request callback. -/
private def blocks : DependentVector Block := .ofFn blockRow

/-- Each aggregate entry retains its complete original row construction. -/
private theorem block_original (side : Fin 4) : blocks.get side = blockRow side :=
  DependentVector.ofFn_get blockRow side

/-- Every row keeps the complete SAME two original programme observations. -/
private theorem block_observations (side : Fin 4) : (blocks.get side).1 =
    (physicalObservations.get side, (Corners.Output.sourceReadings.get side).1) :=
  congrArg (fun actual : Block side => actual.1) (block_original side)

/-- Read only the already completed local aggregate controller. -/
private def block_meaning (side : Fin 4) : NamedEquivalent
    (CoherentNamed.add (sideHead side) (cornerHead side)).name
    (CoherentNamed.add (angularObservations.get side) (blockValue side)).name := (blocks.get side).2

/-- Retain the complete ordered source-frame coefficient from all eight independently scanned occurrences. -/
@[expose] public def sourceCount : Int := blockCount 0 + (blockCount 1 + (blockCount 2 + blockCount 3))

/-- Genuine whole-path coordinate laws derive this source-frame count, independently of output arithmetic. -/
private theorem source_count : sourceCount = 1 := by
  exact (congrArg₂ Int.add
    (congrArg₂ Int.add (side_crossings 0) (corner_crossings 0))
    (congrArg₂ Int.add
      (congrArg₂ Int.add (side_crossings 1) (corner_crossings 1))
      (congrArg₂ Int.add
        (congrArg₂ Int.add (side_crossings 2) (corner_crossings 2))
        (congrArg₂ Int.add (side_crossings 3) (corner_crossings 3))))).trans (by decide)

section GeometricWords

open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Chain

/-- Actual constant corner-frame multiplication preserves the complete original corner turn and both cut corrections.

The same positive Gram clearing and fixed frame factor act on the entire
original affine ray path. Both supplied preparations, denominator domains
and independently computed scans remain unchanged.
-/
private theorem geometric_corner_readings (side : Fin 4) :
    (Normalized.corners.get side).traversal.turn = (Corners.scans.get side).traversal.turn ∧
      (Normalized.corners.get side).traversal.crossings - (Corners.scans.get side).traversal.crossings =
        Direction.branchCarry (Normalized.corners.get side).traversal.initial.direction
          (Normalized.corners.get side).traversal.terminal.direction -
        Direction.branchCarry (Corners.scans.get side).traversal.initial.direction
          (Corners.scans.get side).traversal.terminal.direction := by
  let original := Corners.Output.sourcePrepared side
  let physical := Corners.Output.physical side
  let amount := (Corners.Output.clearing side)⁻¹
  let factor := Pair.scale amount (Corners.Output.factor side)
  have nonzero : Corners.Output.clearing side ≠ 0 := (Corners.Output.clearing_positive side).ne'
  have factorNonzero : factor ≠ 0 := by
    intro zero
    have cleared := congrArg (Pair.scale (Corners.Output.clearing side)) zero
    have retained : Pair.scale (Corners.Output.clearing side) factor = Corners.Output.factor side :=
      (Pair.scale_scale _ _ _).trans
        ((congrArg (fun scalar : Rational => Pair.scale scalar (Corners.Output.factor side))
          (Fraction.Field.mul_inv_cancel _ nonzero)).trans (Pair.scale_one _))
    have image : Pair.scale (Corners.Output.clearing side) (0 : Pair Rational 1) = 0 := by
      apply Pair.ext <;> change _ * 0 = 0 <;> exact Fraction.Field.mul_zero_direct _
    exact Traces.nonzero side 1 (by decide) (by decide) (retained.symm.trans (cleared.trans image))
  have sourceDefined (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (Corners.curves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((Corners.denominator side time).symm.trans zero)
  have positions (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      original.position 1 time =
        (⟨(Corners.starts.get side).re + time * ((Corners.finishes.get side).re - (Corners.starts.get side).re),
          (Corners.starts.get side).im + time * ((Corners.finishes.get side).im - (Corners.starts.get side).im)⟩ :
          Pair Rational 1) := by
    change (⟨((Corners.curves.get side).point time).re, ((Corners.curves.get side).point time).im⟩ :
      Pair Rational 1) = _
    rewrite [Corners.curve_original, Line.segment_point]
    rfl
  have multiple (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      physical.position 1 time = factor * original.position 1 time := by
    have product := Corners.Output.product_position side time
    have cleared := congrArg (Pair.scale amount) product
    have retained : Pair.scale amount (Pair.scale (Corners.Output.clearing side)
        (physical.position 1 time)) = physical.position 1 time :=
      (Pair.scale_scale _ _ _).trans
        ((congrArg (fun scalar : Rational => Pair.scale scalar (physical.position 1 time))
          (Fraction.Field.inv_mul_cancel _ nonzero)).trans (Pair.scale_one _))
    exact (cleared.trans retained).symm.trans (Pair.scale_mul _ _ _).symm
  have actual := original.affine_similarity_readings physical
    (Corners.scans.get side) (Normalized.corners.get side)
    (⟨(Corners.starts.get side).re, (Corners.starts.get side).im⟩ : Pair Rational 1)
    ⟨(Corners.finishes.get side).re, (Corners.finishes.get side).im⟩ factor factorNonzero false
    sourceDefined (fun time _ _ => Line.segment_defined _ _ time) positions multiple
    (.inl (Corners.noncollinear side))
  exact ⟨actual.1, actual.2.trans (Purelib.Data.Int.Arithmetic.sub_zero _)⟩

/-- The same original side and corner samples telescope their actual closed eight-occurrence source word.

Both original endpoint direction meetings are derived from the retained
physical source points and frames. The complete signed crossing fold is
read only after this genuine closing incidence; no projected or desired
winding, source-count or zero-frame-charge premise is supplied.
-/
public theorem source_turn_reading :
    let positive : (0 : Rational) < 1 := by decide
    let sourceEdges : Bool × Fin 4 → PolynomialEdge := fun item =>
      Bool.casesOn item.1 (retained.get item.2).preparation.edge (Corners.preparations.get item.2).edge
    let sourceComparisons : (item : Bool × Fin 4) → Comparison (sourceEdges item) 1 := fun item =>
      Bool.casesOn (motive := fun kind => Comparison (sourceEdges (kind, item.2)) 1)
        item.1 (Scans.scans.get item.2) (Corners.scans.get item.2)
    Lifted.sum positive (fun item => (sourceComparisons item).traversal.turn) Connectors.word =
      Lifted.integerTurns positive sourceCount := by
  intro positive sourceEdges sourceComparisons
  let sourceTurns := fun item => (sourceComparisons item).traversal.turn
  let first := fun item => (sourceComparisons item).traversal.initial.direction
  let last := fun item => (sourceComparisons item).traversal.terminal.direction
  have meets (item : Bool × Fin 4) : last item = first (Connectors.successor item) := by
    rcases item with ⟨kind, side⟩
    cases kind
    · exact Corners.leaving_phase side
    · exact Corners.arriving_phase side
  have path : PathBoundary.PathEndpoints first last Connectors.word (first (false, 0)) (first (false, 0)) := by
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 0)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 0)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 1)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 1)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 2)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 2)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (false, 3)).symm ?_)
    refine .cons (PathBoundary.PathEndpoints.castStart (meets (true, 3)).symm ?_)
    exact .nil (first (false, 0))
  have count : ((Connectors.word.map
      (fun item => (sourceComparisons item).traversal.crossings)).foldl Int.add 0) = sourceCount := by
    change 0 + (Scans.scans.get 0).traversal.crossings +
      (Corners.scans.get 0).traversal.crossings + (Scans.scans.get 1).traversal.crossings +
      (Corners.scans.get 1).traversal.crossings + (Scans.scans.get 2).traversal.crossings +
      (Corners.scans.get 2).traversal.crossings + (Scans.scans.get 3).traversal.crossings +
      (Corners.scans.get 3).traversal.crossings = _
    dsimp only [sourceCount, blockCount]
    omega0
  have telescope := Comparison.sum_initial_compose_turn sourceComparisons positive Connectors.word path
  have complete := Lifted.compose_left_cancel (Lifted.positiveTurn positive (first (false, 0))) _ _ telescope
  exact complete.trans (congrArg (Lifted.integerTurns positive) count)

/-- Genuine side products and corner similarity identify the same complete physical and source-frame charge inventories.

The source-frame path closes by its actual side/corner endpoint meetings.
Its original independent count and the complete frame-scan count are read
only after all local full-turn and cut relations have been derived. The
physical count retains the original eight-segment realization and its
independent geometric Euler construction.
-/
public theorem geometric_integer_balance : sourceCount + Sewing.signedCount =
    Normalized.Period.original.chain.crossings := by
  let positive : (0 : Rational) < 1 := by decide
  let sourceEdges : Bool × Fin 4 → PolynomialEdge := fun item =>
    Bool.casesOn item.1 (retained.get item.2).preparation.edge (Corners.preparations.get item.2).edge
  let sourceComparisons : (item : Bool × Fin 4) → Comparison (sourceEdges item) 1 := fun item =>
    Bool.casesOn (motive := fun kind => Comparison (sourceEdges (kind, item.2)) 1)
      item.1 (Scans.scans.get item.2) (Corners.scans.get item.2)
  let sourceTurns := fun item => (sourceComparisons item).traversal.turn
  have sourceReading : Lifted.sum positive sourceTurns Connectors.word =
      Lifted.integerTurns positive sourceCount := source_turn_reading
  let frameTurns : Bool × Fin 4 → Lifted (1 : Rational) := fun item =>
    Bool.casesOn item.1 (Traces.Sources.scans.get item.2).traversal.turn (Lifted.zero positive)
  have row (item : Bool × Fin 4) (_member : item ∈ Connectors.word) :
      Normalized.Period.turns item = Lifted.compose (frameTurns item) (sourceTurns item) := by
    rcases item with ⟨kind, side⟩
    cases kind
    · exact (physical_scan_product_readings side).1
    · exact (geometric_corner_readings side).1.trans
        (Lifted.zero_compose positive (Corners.scans.get side).traversal.turn).symm
  have frameStutters : Lifted.sum positive frameTurns Connectors.word =
      Lifted.sum positive (fun side => (Traces.Sources.scans.get side).traversal.turn) Jacobian.Cycle.word := by
    change Lifted.compose (Traces.Sources.scans.get 0).traversal.turn
      (Lifted.compose (Lifted.zero positive)
      (Lifted.compose (Traces.Sources.scans.get 1).traversal.turn
      (Lifted.compose (Lifted.zero positive)
      (Lifted.compose (Traces.Sources.scans.get 2).traversal.turn
      (Lifted.compose (Lifted.zero positive)
      (Lifted.compose (Traces.Sources.scans.get 3).traversal.turn
      (Lifted.compose (Lifted.zero positive) (Lifted.zero positive)))))))) = _
    rewrite [Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose]
    rfl
  have frameReading : Lifted.sum positive frameTurns Connectors.word =
      Lifted.integerTurns positive Sewing.signedCount :=
    frameStutters.trans ((Comparison.sum_turns_of_endpoints Traces.Sources.scans.get positive
      Jacobian.Cycle.word Jacobian.Cycle.endpoint_order).trans
        (congrArg (Lifted.integerTurns positive) Jacobian.Cycle.crossing_sum_reading))
  have split := (Lifted.sum_congr positive Connectors.word Normalized.Period.turns
    (fun item => Lifted.compose (frameTurns item) (sourceTurns item)) row).trans
      (Lifted.sum_compose positive frameTurns sourceTurns Connectors.word)
  have geometric : Lifted.compose (Lifted.integerTurns positive Sewing.signedCount)
      (Lifted.integerTurns positive sourceCount) =
      Lifted.integerTurns positive Quadrilateral.disk.eulerCharacteristic :=
    (congrArg₂ Lifted.compose frameReading sourceReading).symm.trans
      (split.symm.trans Normalized.Period.full_turn)
  rewrite [Lifted.integerTurns_compose] at geometric
  have counts := congrArg (fun turn : Lifted (1 : Rational) => turn.winding) geometric
  change Sewing.signedCount + sourceCount = Quadrilateral.disk.eulerCharacteristic at counts
  exact (Int.add_comm sourceCount Sewing.signedCount).trans
    (counts.trans Normalized.Period.euler_count.symm)

end GeometricWords

/-- The actual signed count agrees with the independent physical Euler and original frame scanner inventories. -/
public theorem integer_balance : sourceCount + Sewing.signedCount =
    Quadrilateral.disk.eulerCharacteristic :=
  geometric_integer_balance.trans Normalized.Period.euler_count

/-- The exact last two source-frame block readings sew at their same retained anchor. -/
private def final_pair : NamedEquivalent
    (CoherentNamed.add (blockValue 2) (blockValue 3)).name
    (CoherentNamed.add (subtractName (first 0) (first 2))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))) Anchors.canonicalFolds.1)).name := by
  exact Endpoint.joinedAnchored (first 2) (first 3) (first 0) Anchors.canonicalFolds.1
    (blockCount 2 : Canonical) (blockCount 3 : Canonical)

/-- The final three source-frame blocks retain the same original initial and terminal anchors. -/
private def final_three : NamedEquivalent
    (CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3))).name
    (CoherentNamed.add (subtractName (first 0) (first 1))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((blockCount 1 : Canonical) + ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))))
          Anchors.canonicalFolds.1)).name := by
  let tail := CoherentNamed.add (subtractName (first 0) (first 2))
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))) Anchors.canonicalFolds.1)
  have before := Congruence.coherentAdd_respects (blockValue 1) (blockValue 1)
    (CoherentNamed.add (blockValue 2) (blockValue 3)) tail (NamedEquivalent.refl _) final_pair
  have joined : NamedEquivalent (CoherentNamed.add (blockValue 1) tail).name
      (CoherentNamed.add (subtractName (first 0) (first 1))
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          ((blockCount 1 : Canonical) + ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))))
            Anchors.canonicalFolds.1)).name := by
    exact Endpoint.joinedAnchored (first 1) (first 2) (first 0) Anchors.canonicalFolds.1
      (blockCount 1 : Canonical) ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))
  exact before.trans joined

/-- All eight source-frame occurrences telescope both complete anchor banks and retain their full signed count. -/
private def closed_readings : NamedEquivalent
    (CoherentNamed.add (blockValue 0)
      (CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3)))).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (sourceCount : Canonical)) Anchors.canonicalFolds.1).name := by
  let tail := CoherentNamed.add (subtractName (first 0) (first 1))
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((blockCount 1 : Canonical) + ((blockCount 2 : Canonical) + (blockCount 3 : Canonical))))
        Anchors.canonicalFolds.1)
  let count := (blockCount 0 : Canonical) +
    ((blockCount 1 : Canonical) + ((blockCount 2 : Canonical) + (blockCount 3 : Canonical)))
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact count) Anchors.canonicalFolds.1
  have before := Congruence.coherentAdd_respects (blockValue 0) (blockValue 0)
    (CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3))) tail
    (NamedEquivalent.refl _) final_three
  have joined : NamedEquivalent (CoherentNamed.add (blockValue 0) tail).name
      (CoherentNamed.add (subtractName (first 0) (first 0)) increment).name := by
    exact Endpoint.joinedAnchored (first 0) (first 1) (first 0) Anchors.canonicalFolds.1
      (blockCount 0 : Canonical)
      ((blockCount 1 : Canonical) + ((blockCount 2 : Canonical) + (blockCount 3 : Canonical)))
  have zero : NamedEquivalent (subtractName (first 0) (first 0)).name
      (CoherentNamed.Coherence.exact 0).name := Neg.coherentAdd_neg_right _
  have cancel := Congruence.coherentAdd_respects _ _ increment increment zero (NamedEquivalent.refl _)
  have actual := before.trans (joined.trans (cancel.trans (Add.coherentAdd_zero_left increment)))
  have same : (sourceCount : Canonical) = count := by
    dsimp only [sourceCount, count]
    rewrite [IntCast.add, IntCast.add, IntCast.add]
    rfl
  exact Eq.ndrec (motive := fun scalar : Canonical => NamedEquivalent
    (CoherentNamed.add (blockValue 0)
      (CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3)))).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact scalar) Anchors.canonicalFolds.1).name) actual same.symm

/-- The original complete physical source fold retains its eight alternating saved head callbacks and multiplicities. -/
private theorem physical_output_original : Normalized.Output.physicalOutput =
    CoherentNamed.add (sideHead 0) (CoherentNamed.add (cornerHead 0)
      (CoherentNamed.add (sideHead 1) (CoherentNamed.add (cornerHead 1)
        (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
          (CoherentNamed.add (sideHead 3)
            (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)))))))) := by
  have same := congrArg
    (fun positions : List (Fin Connectors.word.length) =>
      Gaussian.Coherent.Additive.Sum.sumList
      (positions.map Normalized.Output.physicalHeadAt)) Normalized.Period.original.positions_eq
  exact same

/-- The final two physical occurrences retain their actual frame output beside the same source-frame block reading. -/
private def last_block : NamedEquivalent
    (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0))).name
    (CoherentNamed.add (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0))
      (blockValue 3)).name :=
  (Congruence.coherentAdd_respects (sideHead 3) (sideHead 3)
    (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)) (cornerHead 3)
    (NamedEquivalent.refl _) (Add.coherentAdd_zero_right (cornerHead 3))).trans
      ((block_meaning 3).trans
        (Congruence.coherentAdd_respects (angularObservations.get 3)
          (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0))
          (blockValue 3) (blockValue 3) (Add.coherentAdd_zero_right (angularObservations.get 3)).symm
          (NamedEquivalent.refl _)))

/-- The final four occurrences preserve both original frame heads and their ordered anchored source-frame readings. -/
private def last_two_blocks : NamedEquivalent
    (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
      (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0))))).name
    (CoherentNamed.add
      (CoherentNamed.add (angularObservations.get 2)
        (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0)))
      (CoherentNamed.add (blockValue 2) (blockValue 3))).name :=
  (Add.coherentAdd_assoc (sideHead 2) (cornerHead 2)
    (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)))).symm.trans
      ((Congruence.coherentAdd_respects
        (CoherentNamed.add (sideHead 2) (cornerHead 2))
        (CoherentNamed.add (angularObservations.get 2) (blockValue 2))
        (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)))
        (CoherentNamed.add (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0))
          (blockValue 3)) (block_meaning 2) last_block).trans
        (coherentAdd_interchange (angularObservations.get 2) (blockValue 2)
          (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0)) (blockValue 3)))

/-- The final six occurrences preserve their exact physical ordering and all original frame-source heads. -/
private def last_three_blocks : NamedEquivalent
    (CoherentNamed.add (sideHead 1) (CoherentNamed.add (cornerHead 1)
      (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
        (CoherentNamed.add (sideHead 3)
          (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0))))))).name
    (CoherentNamed.add
      (CoherentNamed.add (angularObservations.get 1)
        (CoherentNamed.add (angularObservations.get 2)
          (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0))))
      (CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3)))).name :=
  (Add.coherentAdd_assoc (sideHead 1) (cornerHead 1)
    (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
      (CoherentNamed.add (sideHead 3)
        (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)))))).symm.trans
      ((Congruence.coherentAdd_respects
        (CoherentNamed.add (sideHead 1) (cornerHead 1))
        (CoherentNamed.add (angularObservations.get 1) (blockValue 1))
        (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
          (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0)))))
        (CoherentNamed.add
          (CoherentNamed.add (angularObservations.get 2)
            (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0)))
          (CoherentNamed.add (blockValue 2) (blockValue 3))) (block_meaning 1) last_two_blocks).trans
        (coherentAdd_interchange (angularObservations.get 1) (blockValue 1)
          (CoherentNamed.add (angularObservations.get 2)
            (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0)))
          (CoherentNamed.add (blockValue 2) (blockValue 3))))

/-- The actual eight-occurrence physical fold sews into its retained frame output and source-frame period.

Every original source, programme, head, normalization, scanner and complete
endpoint anchor remains retained. Consecutive source-frame readings cancel
only their same actual middle anchors. The original frame-form whole fold
is an explicit operand; its source reading and independent scan inventory
remain separate and no extending-frame output is discarded.
-/
public def source_meaning : NamedEquivalent Normalized.Output.physicalOutput.name
    (CoherentNamed.add angularOutput
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (sourceCount : Canonical)) Anchors.canonicalFolds.1)).name := by
  let remainder := CoherentNamed.add (sideHead 1) (CoherentNamed.add (cornerHead 1)
    (CoherentNamed.add (sideHead 2) (CoherentNamed.add (cornerHead 2)
      (CoherentNamed.add (sideHead 3) (CoherentNamed.add (cornerHead 3) (CoherentNamed.Coherence.exact 0))))))
  let frameTail := CoherentNamed.add (angularObservations.get 1)
    (CoherentNamed.add (angularObservations.get 2)
      (CoherentNamed.add (angularObservations.get 3) (CoherentNamed.Coherence.exact 0)))
  let rayTail := CoherentNamed.add (blockValue 1) (CoherentNamed.add (blockValue 2) (blockValue 3))
  have grouped := (Add.coherentAdd_assoc (sideHead 0) (cornerHead 0) remainder).symm
  have compared := Congruence.coherentAdd_respects
    (CoherentNamed.add (sideHead 0) (cornerHead 0))
    (CoherentNamed.add (angularObservations.get 0) (blockValue 0)) remainder
    (CoherentNamed.add frameTail rayTail) (block_meaning 0) last_three_blocks
  have separated := coherentAdd_interchange (angularObservations.get 0) (blockValue 0) frameTail rayTail
  have physical : NamedEquivalent
      (CoherentNamed.add (sideHead 0) (CoherentNamed.add (cornerHead 0) remainder)).name
      (CoherentNamed.add angularOutput (CoherentNamed.add (blockValue 0) rayTail)).name :=
    grouped.trans (compared.trans separated)
  have original := Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (CoherentNamed.add angularOutput (CoherentNamed.add (blockValue 0) rayTail)).name)
      physical physical_output_original.symm
  exact original.trans (Congruence.coherentAdd_respects angularOutput angularOutput
    (CoherentNamed.add (blockValue 0) rayTail)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (sourceCount : Canonical)) Anchors.canonicalFolds.1)
    (NamedEquivalent.refl angularOutput.name) closed_readings)

/-- The derived integer relation retains the SAME independent physical, source-frame and frame-path scan inventories. -/
public theorem scanner_balance : sourceCount + Sewing.signedCount = Normalized.Period.original.chain.crossings :=
  integer_balance.trans Normalized.Period.euler_count.symm

/-- Reordering only the two integer summands preserves the actual physical whole-path scanner count. -/
private theorem frame_scanner_balance : Sewing.signedCount + sourceCount =
    Normalized.Period.original.chain.crossings :=
  (Int.add_comm Sewing.signedCount sourceCount).trans scanner_balance

/-- The same two completed anchor telescopes interpret the physical fold with its actual full scanner count.

The first telescope is the source-frame side/corner incidence derived here.
The second is the already retained frame-form word's genuine physical
point, sample and Prefix incidence. Both independent signed inventories
remain in the comparison until the finite geometric scanner equation is
applied. No output is replaced by zero and neither source bank is replayed.
-/
private def scanner_period_reading : NamedEquivalent Normalized.Output.physicalOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Normalized.Period.original.chain.crossings : Canonical)) Anchors.canonicalFolds.1).name := by
  let frameCoefficient := CoherentNamed.Coherence.exact (Sewing.signedCount : Canonical)
  let sourceCoefficient := CoherentNamed.Coherence.exact (sourceCount : Canonical)
  let sourcePeriod := CoherentNamed.mul sourceCoefficient Anchors.canonicalFolds.1
  let framePeriod := CoherentNamed.mul frameCoefficient Anchors.canonicalFolds.1
  let pair := CoherentNamed.add frameCoefficient sourceCoefficient
  have original := source_meaning.trans
    (Congruence.coherentAdd_respects angularOutput framePeriod sourcePeriod sourcePeriod
      Sewing.source_meaning (NamedEquivalent.refl sourcePeriod.name))
  have scalar := (Gaussian.Name.Coherent.Exact.Arithmetic.exact_add
    (Sewing.signedCount : Canonical) (sourceCount : Canonical))
  have product := (Distributive.coherentAdd_mul_right frameCoefficient sourceCoefficient
    Anchors.canonicalFolds.1).symm.trans
      (Product.Congruence.coherentMul_respects pair
        (CoherentNamed.Coherence.exact ((Sewing.signedCount : Canonical) + (sourceCount : Canonical)))
        Anchors.canonicalFolds.1 Anchors.canonicalFolds.1 scalar
        (NamedEquivalent.refl Anchors.canonicalFolds.1.name))
  have coefficient : (Normalized.Period.original.chain.crossings : Canonical) =
      (Sewing.signedCount : Canonical) + (sourceCount : Canonical) :=
    (congrArg (fun count : Int => (count : Canonical)) frame_scanner_balance.symm).trans (IntCast.add _ _)
  exact Eq.ndrec (motive := fun count : Canonical => NamedEquivalent Normalized.Output.physicalOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact count) Anchors.canonicalFolds.1).name)
      (original.trans product) coefficient.symm

end Jacobian.Boundary.PhysicalSources.Relative.SourceSewing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
