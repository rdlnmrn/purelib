module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Surface.DiskClosure.Extend
import Purelib.Data.Rat.Fraction

/-! # Complete the retained finite cut through the original infinity disks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact sourceContacts)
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
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Extend the actual saved finite cut into the full closed curve's sole polygon.

The original finite patch enters with the same cut slots and selected
assembly. Only appended disk triangles enter the remaining seam search.
The returned polygon is the same sole patch of that retained forest.
-/
public def prepareClosedCut (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest) :
    (forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces) ×
      SewingConnected.SewingForest.SinglePolygon forest :=
  let forest := closed.extendForest finite
  ⟨forest, perimeter.closedSinglePolygon closed coordinates finite forest⟩

set_option cleanup.letToHave false in
/-- The same original finite contacts survive in order in the actual saved closed cut.

The original face embeddings retain each contact's ordered corners. The
sole polygon is read from this exact forest extension and contains the
original contacts as one contiguous block.
-/
public theorem prepareClosedCut_contacts (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    ((sourceContacts finite.patch.assembly).map closed.embedContact).IsInfix
      (sourceContacts whole.2.patch.assembly) :=
  closed.contacts_infix_extendForest finite (perimeter.prepareClosedCut closed coordinates finite).2

set_option cleanup.letToHave false in
/-- The original finite contact keeps its paid bound in the actual closed cut.

The retained corner bank takes the original finite values on the source
prefix and the supplied disk values on their original appended rows.
-/
public theorem prepareClosedCut_finite_contact_bound (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (contact : SourceContact attached.1.val.family.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts finite.patch.assembly)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (component : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get component).1.length → PrimitiveValues 3)
    {tolerance : Rational} (paid : contact.mismatch finiteValues ≤ tolerance) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    closed.embedContact contact ∈ sourceContacts whole.2.patch.assembly ∧
      (closed.embedContact contact).mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ tolerance :=
  closed.embedContact_bound_extendForest finite (perimeter.prepareClosedCut closed coordinates finite).2
    contact member finiteValues diskValues paid

/-- Read the exact extended forest from the saved closed-cut pair. -/
public theorem prepareClosedCut_forest_eq (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest) :
    (perimeter.prepareClosedCut closed coordinates finite).1 = closed.extendForest finite := (rfl)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
