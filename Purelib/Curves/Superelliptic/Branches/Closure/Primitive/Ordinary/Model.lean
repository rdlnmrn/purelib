module

import Purelib.Curves.Superelliptic.Branches.Closure.Primitive.Ordinary
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host.Model
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Polynomial integration on the original ordinary host edge of a closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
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
/-- Read the exact integral of the original ordinary host cell on the closed cut.

The model's coordinate uses the same directed mesh endpoints, and its
coefficient pullback consumes the complete mixed polynomial from the same
paid leaf and sheet. The retained derivative law identifies its integral
with the original attached source increment.
-/
public theorem closedOrdinaryHostCell_increment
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
    (cell : Fin prepared.faces.regulars.length) {edge : OrientedEdge (fine.2.val.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (fine.2.val.mesh cell) edge)
    (branches : (row : Fin caps.counts.count) →
      Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (disks : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let segment := payment.2.2.hostCell (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (faces := prepared.faces) (cells := prepared.cells) (refined := fine.2.val)
      (coordinates := coordinates) (rows := rows) (models := models) cell host
    let assembly := attached.1.val.assembly
    let finite := attached.1.val.family
    let ordinary := Coordinates.sourceOfHost fine.2.val assembly cell host
    let finiteValues := finite.cornerValues (payment.cornerValues assembly) branches
    let attachedSource := closed.2.val.attachSource (finite.attachSource ordinary)
    segment.model.integralSample = attachedSource.increment (closed.2.val.cornerValues finiteValues disks) := by
  intros segment assembly finite ordinary finiteValues attachedSource
  let point := (fine.2.val.mesh cell).vertices.coordinate
  let primitive := payment.2.2.atHost cell host
  have read := perimeter.closedOrdinaryHost_increment closed payment cell host branches disks
  change attachedSource.increment (closed.2.val.cornerValues finiteValues disks) =
    primitive.primitive.value.eval (point host.edge.finish) -
      primitive.primitive.value.eval (point host.edge.start) at read
  exact (segment.integralSample_primitive primitive.primitive.value primitive.primitive.derivative_eq).trans
    read.symm

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
