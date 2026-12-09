module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! Exact cancellation of the shared cap primitive on the original inner filling. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)
open SewnPrimitiveFaces (corner)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

namespace Collar.InnerFilling

variable {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
  {indices : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {stage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}

/-- Evaluate the one cap primitive at the three original inner parameters of a filled face.

The same original inner triangle supplies all three retained vertex
indices. The supplied dense primitive belongs to the chart model shared
with the annular faces.
-/
public def primitiveCorners (filled : InnerFilling polygon collar indices)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (face : Fin (collar.count - 3 + 1)) : PrimitiveValues 3 :=
  let triangle := filled.val.1.val.faces face
  vectorOfFn fun slot => primitive.value.eval (collar.inner (corner triangle slot))

/-- Opposite directed contacts of the original inner filling cancel exactly.

Projected reversal identifies the original retained inner parameters.
The two increments therefore subtract the same two primitive values in
opposite orders.
-/
public theorem primitive_contact_cancel (filled : InnerFilling polygon collar indices)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (contact : SourceContact filled.val.1.val.faces) :
    contact.left.increment (filled.primitiveCorners primitive) +
      contact.right.increment (filled.primitiveCorners primitive) = 0 := by
  let left := contact.left.project filled.val.1.val.faces
  let right := contact.right.project filled.val.1.val.faces
  let value (vertex : Fin polygon.joinedReadings.length) := primitive.value.eval (collar.inner vertex)
  have start : value right.start = value left.finish :=
    congrArg (fun edge : Stokes.OrientedEdge polygon.joinedReadings.length => value edge.start) contact.opposite
  have finish : value right.finish = value left.start :=
    congrArg (fun edge : Stokes.OrientedEdge polygon.joinedReadings.length => value edge.finish) contact.opposite
  have read (face : Fin (collar.count - 3 + 1)) (slot : Fin 3) :
      filled.primitiveCorners primitive face slot = value (corner (filled.val.1.val.faces face) slot) :=
    vectorOfFn_apply (fun index => value (corner (filled.val.1.val.faces face) index)) slot
  change
    (filled.primitiveCorners primitive contact.left.source contact.left.last -
      filled.primitiveCorners primitive contact.left.source contact.left.first) +
    (filled.primitiveCorners primitive contact.right.source contact.right.last -
      filled.primitiveCorners primitive contact.right.source contact.right.first) = 0
  rw [read, read, read, read]
  change (value left.finish - value left.start) + (value right.finish - value right.start) = 0
  rw [start, finish]
  ring1

end Collar.InnerFilling

end ParameterPath.Polygon
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
