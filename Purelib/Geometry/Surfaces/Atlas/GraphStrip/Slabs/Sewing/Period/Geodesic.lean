module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Observation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Boundary
import Purelib.Data.Rat.Bounds.Abs

/-! # Smooth and connection readings of the retained sewn boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational}
variable {layout : Sewing strips cuts points} {identifications : layout.Identifications}
variable {metric : Field} {partials : Field.Expressions metric}
variable {jets : EdgeJetBank layout} {connection : Connection.Expressions metric partials}
variable {grid clock : QuarterPeriod.Quadrature}
variable {prepared : layout.Preparation identifications} {accepted : prepared.Accepted}

namespace EdgeJetBank

/-- Select the same original jets at the actual exterior slots of the checked sewing. -/
public def exterior (jets : EdgeJetBank layout)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    BoundaryJets prepared accepted :=
  ⟨prepared.boundary accepted, rfl,
    DependentVector.ofFn fun index => jets.atCorner (layout.incidence.property.boundaryCorner index)⟩

/-- The exterior bank consumes the original retained occurrence's jet. -/
public theorem exterior_get (jets : EdgeJetBank layout)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted)
    (index : Fin layout.triangulation.boundary.length) :
    (jets.exterior prepared accepted).edges.get index =
      jets.atCorner (layout.incidence.property.boundaryCorner index) :=
  DependentVector.ofFn_get _ index

end EdgeJetBank

/-- Intrinsic geodesic turning of the original directed occurrence on the supplied period grid. -/
@[expose] public def EdgeJet.smoothCoefficient {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (connection : Connection.Expressions metric partials) (grid : QuarterPeriod.Quadrature) : Rational → Rational :=
  weightedTurningCoefficient jet.first jet.second connection grid.density

/-- The first-axis connection of the same directed occurrence on the supplied period grid. -/
@[expose] public def EdgeJet.connectionCoefficient {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (connection : Connection.Expressions metric partials) (grid : QuarterPeriod.Quadrature) : Rational → Rational :=
  weightedConnectionCoefficient jet.first connection grid.density

/-- The original smooth observations on the shared occurrence bank. -/
public abbrev GeodesicSamples (jets : EdgeJetBank layout) (connection : Connection.Expressions metric partials)
    (grid clock : QuarterPeriod.Quadrature) :=
  EdgeSamples jets (fun _ jet => jet.smoothCoefficient connection grid) clock

/-- The original first-axis connection observations on the same occurrence bank. -/
public abbrev ConnectionSamples (jets : EdgeJetBank layout) (connection : Connection.Expressions metric partials)
    (grid clock : QuarterPeriod.Quadrature) :=
  EdgeSamples jets (fun _ jet => jet.connectionCoefficient connection grid) clock

namespace GeodesicSamples

/-- Observe the intrinsic geodesic coefficient once at each original directed occurrence. -/
public def observe (jets : EdgeJetBank layout) (connection : Connection.Expressions metric partials)
    (grid clock : QuarterPeriod.Quadrature) : GeodesicSamples jets connection grid clock :=
  EdgeSamples.observe jets (fun _ jet => jet.smoothCoefficient connection grid) clock

/-- The original smooth whole and exterior readings have the exact signed common-clock correction.

Reversal follows from the original two quotient jets of each genuine sewn
mate, evaluated on the same rational metric and density.
-/
public theorem whole_sub_exterior_eq (samples : GeodesicSamples jets connection grid clock)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    EdgeSamples.whole samples - EdgeSamples.exterior samples = (1 / 2 : Rational) ^ clock.depth *
      EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.smoothCoefficient connection grid) :=
  EdgeSamples.whole_sub_exterior_eq samples fun first last paired time inside => by
    let firstJet := jets.atCorner first
    let lastJet := jets.atCorner last
    exact weightedTurningCoefficient_reverse firstJet.first lastJet.first firstJet.second lastJet.second
      connection connection grid.density (prepared.edgeJets_reversed accepted paired firstJet lastJet)
      time inside.1 inside.2

/-- The magnitude of the smooth whole and exterior difference is paid by the exact signed seam total. -/
public theorem abs_whole_sub_exterior_eq (samples : GeodesicSamples jets connection grid clock)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    Fraction.abs (EdgeSamples.whole samples - EdgeSamples.exterior samples) =
      (1 / 2 : Rational) ^ clock.depth *
        Fraction.abs (EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.smoothCoefficient connection grid)) := by
  rw [samples.whole_sub_exterior_eq prepared accepted, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Fraction.Order.Arithmetic.pow_nonneg_direct (by decide +kernel) clock.depth)]

end GeodesicSamples

namespace ConnectionSamples

/-- Observe the first-axis connection once at each original directed occurrence. -/
public def observe (jets : EdgeJetBank layout) (connection : Connection.Expressions metric partials)
    (grid clock : QuarterPeriod.Quadrature) : ConnectionSamples jets connection grid clock :=
  EdgeSamples.observe jets (fun _ jet => jet.connectionCoefficient connection grid) clock

/-- The original connection whole and exterior readings have the exact signed common-clock correction.

The actual first quotient jet reverses along each sewn pair, while both
orientations use the same original rational metric and density.
-/
public theorem whole_sub_exterior_eq (samples : ConnectionSamples jets connection grid clock)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    EdgeSamples.whole samples - EdgeSamples.exterior samples = (1 / 2 : Rational) ^ clock.depth *
      EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.connectionCoefficient connection grid) :=
  EdgeSamples.whole_sub_exterior_eq samples fun first last paired time inside => by
    let firstJet := jets.atCorner first
    let lastJet := jets.atCorner last
    exact weightedConnectionCoefficient_reverse firstJet.first lastJet.first
      connection connection grid.density (prepared.edgeJets_reversed accepted paired firstJet lastJet)
      time inside.1 inside.2

end ConnectionSamples

/-- Adopt the same paid smooth and connection samples and observe the original exterior corner rays.

The supplied exterior bank is the original selection of the retained
jets. Both vectors select the original samples. Only the corner readings
on the checked traversal's adjacent rays require new evaluations.
-/
public def GeodesicSamples.exteriorSamples (smooth : GeodesicSamples jets connection grid clock)
    (connections : ConnectionSamples jets connection grid clock)
    (boundary : BoundaryJets prepared accepted) (original : boundary = jets.exterior prepared accepted) :
    BoundaryJets.Samples boundary connection grid clock :=
  let corners := fun index => ClockCell.taggedReading clock.cells (boundary.cornerCoefficient metric grid index)
  ⟨EdgeSamples.boundaryValues smooth, EdgeSamples.boundaryValues connections, vectorOfFn corners,
    fun index => by
      rw [EdgeSamples.boundaryValues_get]
      let corner := layout.incidence.property.boundaryCorner index
      have retained : boundary.edges.get index = jets.atCorner corner := by
        rw [original]
        exact jets.exterior_get prepared accepted index
      exact (EdgeSamples.atCorner_eq smooth corner).trans
        (congrArg (fun jet : EdgeJet layout corner => ClockCell.taggedReading clock.cells
          (jet.smoothCoefficient connection grid)) retained.symm),
    fun index => by
      rw [EdgeSamples.boundaryValues_get]
      let corner := layout.incidence.property.boundaryCorner index
      have retained : boundary.edges.get index = jets.atCorner corner := by
        rw [original]
        exact jets.exterior_get prepared accepted index
      exact (EdgeSamples.atCorner_eq connections corner).trans
        (congrArg (fun jet : EdgeJet layout corner => ClockCell.taggedReading clock.cells
          (jet.connectionCoefficient connection grid)) retained.symm),
    vectorOfFn_apply corners⟩

/-- The exterior smooth bank selects the same original cached smooth values. -/
public theorem GeodesicSamples.exteriorSamples_smooth (smooth : GeodesicSamples jets connection grid clock)
    (connections : ConnectionSamples jets connection grid clock)
    (boundary : BoundaryJets prepared accepted) (original : boundary = jets.exterior prepared accepted) :
    (smooth.exteriorSamples connections boundary original).smooth = EdgeSamples.boundaryValues smooth := (rfl)

/-- The exterior connection bank selects the same original cached connection values. -/
public theorem GeodesicSamples.exteriorSamples_connections (smooth : GeodesicSamples jets connection grid clock)
    (connections : ConnectionSamples jets connection grid clock)
    (boundary : BoundaryJets prepared accepted) (original : boundary = jets.exterior prepared accepted) :
    (smooth.exteriorSamples connections boundary original).connections =
      EdgeSamples.boundaryValues connections := (rfl)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
