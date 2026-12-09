module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Turning
import Purelib.Geometry.Plane.Point.Affine

/-! # Observations on the actual sewn exterior cycles -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted}

set_option genInjectivity false in
/-- The directed exterior of a checked sewing, with the original position and derivative caches.

The stored cycle order and the quotient jets retain the actual original
exterior occurrences of the same sewn manifold.
-/
structure BoundaryJets (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) where
  /-- The cycles of the accepted original boundary. -/
  boundary : BoundaryComponents (prepared.manifold accepted)
  /-- The cycles come from the actual checked sewing. -/
  boundary_eq : boundary = prepared.boundary accepted
  /-- The actual two derivative caches at each original exterior position. -/
  edges : DependentVector (fun index : Fin layout.triangulation.boundary.length =>
    EdgeJet layout (layout.incidence.property.boundaryCorner index))

namespace BoundaryJets

/-- Prepare the actual exterior traversal and derivative caches once for a checked surface. -/
def ofPreparation (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    BoundaryJets prepared accepted :=
  let boundary := prepared.boundary accepted
  let incidence := layout.incidence.property
  let edges := DependentVector.ofFn fun index => layout.edgeJet (incidence.boundaryCorner index)
  ⟨boundary, rfl, edges⟩

/-- The original smooth geodesic coefficient on a directed exterior edge in raw period units. -/
@[expose] def geodesicCoefficient (saved : BoundaryJets prepared accepted) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (grid : QuarterPeriod.Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    Rational :=
  let jet := saved.edges.get index
  Geodesic.weightedTurningCoefficient jet.first jet.second connection grid.density time

/-- The original first-axis connection coefficient on the same directed exterior edge. -/
@[expose] def connectionCoefficient (saved : BoundaryJets prepared accepted) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (grid : QuarterPeriod.Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    Rational :=
  let jet := saved.edges.get index
  Geodesic.weightedConnectionCoefficient jet.first connection grid.density time

/-- The original signed corner coefficient from the incoming and outgoing exterior rays.

The affine interpolation runs in the metric at the original common vertex.
It retains the orientation of the two rays, including clockwise corners.
-/
@[expose] def cornerCoefficient (saved : BoundaryJets prepared accepted) (metric : Field)
    (grid : QuarterPeriod.Quadrature)
    (index : Fin layout.triangulation.boundary.length) (time : Rational) : Rational :=
  let incoming := saved.edges.get index
  let outgoing := saved.edges.get (saved.boundary.traversal.forward index)
  let vertex := incoming.curve.point 1
  let form := metric.formAt ⟨vertex.re, vertex.im⟩
  let incomingTangent := incoming.first.tangent 1
  let outgoingTangent := outgoing.first.tangent 0
  let first : Point Rational := ⟨incomingTangent.re, incomingTangent.im⟩
  let last : Point Rational := ⟨outgoingTangent.re, outgoingTangent.im⟩
  let ray := Point.Affine.affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  grid.density form.determinant * form.turningForm ray derivative

set_option genInjectivity false in
/-- The two original exterior observations at each retained edge position. -/
structure Samples (saved : BoundaryJets prepared accepted) {metric : Field} {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (grid clock : QuarterPeriod.Quadrature) where
  /-- The original signed smooth contributions in raw period units. -/
  smooth : VectorData Rational layout.triangulation.boundary.length
  /-- The connection part of the same directed smooth contributions. -/
  connections : VectorData Rational layout.triangulation.boundary.length
  /-- The original signed corner contributions in raw period units. -/
  corners : VectorData Rational layout.triangulation.boundary.length
  /-- The smooth entries use exactly the original exterior jets and shared clock. -/
  smooth_eq : ∀ index, smooth.get index = SideCell.taggedReading clock.cells
    (saved.geodesicCoefficient connection grid index)
  /-- The connection entries use the same original exterior jets and clock. -/
  connections_eq : ∀ index, connections.get index = SideCell.taggedReading clock.cells
    (saved.connectionCoefficient connection grid index)
  /-- The corner entries use exactly the original adjacent exterior rays and shared clock. -/
  corners_eq : ∀ index, corners.get index = SideCell.taggedReading clock.cells
    (saved.cornerCoefficient metric grid index)

/-- Observe each original exterior edge and its following corner on one shared clock. -/
@[noinline] def observe (saved : BoundaryJets prepared accepted) {metric : Field}
    {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (grid clock : QuarterPeriod.Quadrature) : Samples saved connection grid clock :=
  let smooth := fun index => SideCell.taggedReading clock.cells (saved.geodesicCoefficient connection grid index)
  let connections := fun index => SideCell.taggedReading clock.cells (saved.connectionCoefficient connection grid index)
  let corners := fun index => SideCell.taggedReading clock.cells (saved.cornerCoefficient metric grid index)
  ⟨vectorOfFn smooth, vectorOfFn connections, vectorOfFn corners,
    vectorOfFn_apply smooth, vectorOfFn_apply connections, vectorOfFn_apply corners⟩

namespace Samples

variable {saved : BoundaryJets prepared accepted}
  {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
  {grid clock : QuarterPeriod.Quadrature}

/-- Sum the original signed smooth observations of one actual boundary cycle. -/
def smoothComponent (samples : Samples saved connection grid clock)
    (index : Fin saved.boundary.decomposition.components.length) : Rational :=
  (((saved.boundary.component index).nodes).map samples.smooth.get).sum

/-- Sum the original signed corner observations of one actual boundary cycle. -/
def cornerComponent (samples : Samples saved connection grid clock)
    (index : Fin saved.boundary.decomposition.components.length) : Rational :=
  (((saved.boundary.component index).nodes).map samples.corners.get).sum

/-- The corner component follows the retained boundary component's original occurrence order. -/
theorem cornerComponent_eq (samples : Samples saved connection grid clock)
    (index : Fin saved.boundary.decomposition.components.length) :
    samples.cornerComponent index = (((saved.boundary.component index).nodes).map samples.corners.get).sum := by
  unfold cornerComponent
  rfl

end Samples

end BoundaryJets

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
