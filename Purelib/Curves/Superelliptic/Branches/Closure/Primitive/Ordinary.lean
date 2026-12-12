module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Ordinary primitive increments through both retained cap attachments -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

/-- Including one original source edge preserves its signed increment in the attached values. -/
private theorem attachSource_increment {vertices newVertices faceCount rowCount : Nat}
    {source : Triangulation vertices faceCount} {map : Fin vertices → Fin newVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin rowCount → List (OrientedTriangle newVertices)}
    (family : FamilyPreparation source map selected remaining rowCount triangles)
    (original : Fin faceCount → PrimitiveValues 3)
    (appended : (row : Fin rowCount) → Fin (triangles row).length → PrimitiveValues 3)
    (edge : SourceEdge faceCount) :
    (family.attachSource edge).increment (family.cornerValues original appended) = edge.increment original :=
  congrArg (fun corners : PrimitiveValues 3 => (corners edge.last - corners edge.first : Canonical))
    (family.cornerValues_ordinary original appended edge.source)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The ordinary increment in the closed cut is the difference of its saved host primitive evaluations.

Both attachments retain the same two ordinary corners. The payment
retains its original leaf, sheet and common primitive stage, so the two
evaluations are at the same host's exact directed mesh points.
-/
public theorem closedOrdinaryHost_increment (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {coordinates : fine.2.val.Coordinates}
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    {models : Coordinates.LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      coordinates inverse current ordinaryStart}
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (payment : Coordinates.OrdinaryCutPayment (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      rows models internal exterior target)
    (cell : Fin prepared.faces.regulars.length) {edge : OrientedEdge (fine.2.val.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.2.val.mesh cell) edge)
    (branches : (row : Fin caps.counts.count) →
      Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (disks : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let assembly := attached.1.val.assembly
    let finite := attached.1.val.family
    let ordinary := Coordinates.sourceOfHost fine.2.val assembly cell host
    let finiteValues := finite.cornerValues (payment.cornerValues assembly) branches
    let attachedSource := closed.2.val.attachSource (finite.attachSource ordinary)
    let polynomial := (payment.2.2.atHost cell host).primitive.value
    let point := (fine.2.val.mesh cell).vertices.coordinate
    attachedSource.increment (closed.2.val.cornerValues finiteValues disks) =
      polynomial.eval (point host.edge.finish) - polynomial.eval (point host.edge.start) := by
  intros assembly finite ordinary finiteValues attachedSource polynomial point
  have outer := attachSource_increment closed.2.val finiteValues disks (finite.attachSource ordinary)
  have inner := attachSource_increment finite (payment.cornerValues assembly) branches ordinary
  exact outer.trans (inner.trans (payment.host_increment assembly cell host))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
