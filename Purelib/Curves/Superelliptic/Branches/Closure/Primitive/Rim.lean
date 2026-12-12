module

public import Purelib.Topology.Surface.DiskClosure.Rim.Contacts
import Purelib.Curves.Superelliptic.Branches.Closure.Primitive.Ordinary
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Surface.DiskClosure.Rim.Mismatch

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original primitive increments at a finite to infinity cut contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Read the original mismatch when both retained rim sources have been identified.

The ordinary source reads the exact leaf primitive along its native
host, while the disk side uses the original positive rim face. Both
ordered contacts retain the same two increments.
-/
public theorem mixed_rim_mismatch_of_sources
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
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
    (branches : (row : Fin caps.counts.count) →
      Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (disks : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (cell : Fin prepared.faces.regulars.length)
    {edge : OrientedEdge (fine.2.val.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.2.val.mesh cell) edge) :
    let family := attached.1.val.family
    let native := Coordinates.sourceOfHost fine.2.val attached.1.val.assembly cell host
    let finite := closed.2.val.attachSource (family.attachSource native)
    let disk := closed.rimSource component position
    (contact.left = finite ∧ contact.right = disk ∨ contact.right = finite ∧ contact.left = disk) →
      let assembly := attached.1.val.assembly
      let finiteValues := attached.1.val.family.cornerValues (payment.cornerValues assembly) branches
      let corners := disks component (Fin.cast (closed.1.get component).word_length.symm position)
      let polynomial := (payment.2.2.atHost cell host).primitive.value
      let coordinate := (fine.2.val.mesh cell).vertices.coordinate
      contact.mismatch (closed.2.val.cornerValues finiteValues disks) =
        normSq ((corners 2 - corners 1) +
          (polynomial.eval (coordinate host.edge.finish) - polynomial.eval (coordinate host.edge.start))) := by
  intros family native finite disk order assembly finiteValues corners polynomial coordinate
  let values := closed.2.val.cornerValues finiteValues disks
  have exactMismatch := closed.rimContact_mismatch finiteValues disks contact finite component position order
  have increment : finite.increment values =
      polynomial.eval (coordinate host.edge.finish) - polynomial.eval (coordinate host.edge.start) :=
    perimeter.closedOrdinaryHost_increment closed payment cell host branches disks
  exact exactMismatch.trans
    (congrArg (fun joined : Canonical => normSq ((corners 2 - corners 1) + joined)) increment)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
