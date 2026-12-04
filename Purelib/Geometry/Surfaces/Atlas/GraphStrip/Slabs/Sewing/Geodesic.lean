module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Reversal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Intrinsic geodesic cancellation on original sewn edge occurrences -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection (Expressions)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational}
variable {layout : Sewing strips cuts points} {identifications : layout.Identifications}
variable {metric : Field} {firstPartials lastPartials : Field.Expressions metric}

/-- Read the intrinsic geodesic contribution of the original edge jet in the common period weight. -/
@[expose] public def EdgeJet.geodesicReading {corner : Corner layout.triangulation}
    (jet : EdgeJet layout corner) (connection : Expressions metric firstPartials)
    (grid : QuarterPeriod.Quadrature) (clock : List ClockCell) : Rational :=
  ClockCell.taggedReading clock (weightedTurningCoefficient jet.first jet.second connection grid.density)

namespace Preparation

variable (result : layout.Preparation identifications) (accepted : result.Accepted)
variable {first last : Corner layout.triangulation} (paired : layout.incidence.property.mate first = some last)
variable (firstJet : EdgeJet layout first) (lastJet : EdgeJet layout last)
include result accepted paired

/-- The accepted original seam completely determines the opposite quotient curve positions and domains. -/
public theorem edgeJets_reversed (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    firstJet.curve.denominatorAt (1 - time) ≠ 0 ∧ lastJet.curve.denominatorAt time ≠ 0 ∧
      lastJet.curve.point time = firstJet.curve.point (1 - time) := by
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_direct (Basic.le_refl _) lower).trans_eq (by ring1)
  have opposite := result.reversed accepted paired (1 - time) complementLower complementUpper
  rw [show (1 : Rational) - (1 - time) = time by ring1] at opposite
  have positions := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) opposite.symm
  exact ⟨firstJet.defined _ complementLower complementUpper, lastJet.defined _ lower upper,
    (EdgeJet.point layout last lastJet time lower upper).trans
      (positions.trans (EdgeJet.point layout first firstJet (1 - time) complementLower complementUpper).symm)⟩

/-- The reverse original seam reading equals the negative of the paired original forward finish tags.

The actual sewn mate and retained quotient jets give the two oriented
readings. The same original rational metric and shared period weight
determine both occurrences.
-/
public theorem geodesicReading_reverse_eq_neg_finish
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (grid clock : QuarterPeriod.Quadrature) :
    lastJet.geodesicReading lastConnection grid clock.cells =
      -(clock.cells.map fun cell => cell.signedLength *
        weightedTurningCoefficient firstJet.first firstJet.second firstConnection grid.density cell.finish).sum :=
  taggedWeightedTurning_reverse_eq_neg_finish firstJet.first lastJet.first firstJet.second lastJet.second
    firstConnection lastConnection grid.density (result.edgeJets_reversed accepted paired firstJet lastJet) clock

/-- Both original low-tag seam observations add to an exact signed endpoint correction. -/
public theorem geodesicReading_add_reverse_eq
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (grid clock : QuarterPeriod.Quadrature) :
    let coefficient := weightedTurningCoefficient firstJet.first firstJet.second firstConnection grid.density
    firstJet.geodesicReading firstConnection grid clock.cells +
      lastJet.geodesicReading lastConnection grid clock.cells =
      (1 / 2 : Rational) ^ clock.depth * (coefficient 0 - coefficient 1) :=
  taggedWeightedTurning_add_reverse_eq firstJet.first lastJet.first firstJet.second lastJet.second
    firstConnection lastConnection grid.density (result.edgeJets_reversed accepted paired firstJet lastJet) clock

/-- The actual common-clock seam residual is bounded by the corresponding original endpoint variations. -/
public theorem geodesicReading_add_reverse_le_cells
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (grid clock : QuarterPeriod.Quadrature) :
    let coefficient := weightedTurningCoefficient firstJet.first firstJet.second firstConnection grid.density
    Fraction.abs (firstJet.geodesicReading firstConnection grid clock.cells +
      lastJet.geodesicReading lastConnection grid clock.cells) ≤
      (clock.cells.map fun cell => cell.signedLength * Fraction.abs (coefficient cell.start -
        coefficient cell.finish)).sum :=
  taggedWeightedTurning_add_reverse_le_cells firstJet.first lastJet.first firstJet.second lastJet.second
    firstConnection lastConnection grid.density (result.edgeJets_reversed accepted paired firstJet lastJet) clock

/-- A bound on the original forward seam's variation pays the two original low-tag readings. -/
public theorem geodesicReading_add_reverse_le
    (firstConnection : Expressions metric firstPartials) (lastConnection : Expressions metric lastPartials)
    (grid clock : QuarterPeriod.Quadrature) (slope : Rational)
    (variation : ∀ start finish, QuarterPeriod.span.Contains start → QuarterPeriod.span.Contains finish →
      let coefficient := weightedTurningCoefficient firstJet.first firstJet.second firstConnection grid.density
      Fraction.abs (coefficient start - coefficient finish) ≤ slope * Fraction.abs (start - finish)) :
    Fraction.abs (firstJet.geodesicReading firstConnection grid clock.cells +
      lastJet.geodesicReading lastConnection grid clock.cells) ≤ slope * (1 / 2 : Rational) ^ clock.depth :=
  taggedWeightedTurning_add_reverse_le firstJet.first lastJet.first firstJet.second lastJet.second
    firstConnection lastConnection grid.density (result.edgeJets_reversed accepted paired firstJet lastJet)
    clock slope variation

end Preparation

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
