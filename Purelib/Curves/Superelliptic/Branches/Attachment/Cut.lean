module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.Attachment.Connectivity.Frame
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Topology.Surface.Sewing.SewingForest.Attachment
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete

/-! # The actual single cut of the finite branch-capped attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The original forest of the retained finite branch-capped faces has a single full cut polygon.

The complete directed edge spine distinguishes all original occurrences.
The actual cap root reaches every retained face using the same internal,
exterior, and cap contacts. The existing forest construction runs once
on those saved faces, and the result retains its sole original patch.
-/
public def prepareCut (attached : AttachmentPreparation fineRealized caps)
    (coordinates : Refinement.Coordinates fine.2.val) (internal : coordinates.InternalContacts)
    (locations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates)
    (contacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates locations) :
    (forest : SewingForest attached.family.attachment.indexed.triangulation.faces) ×
      SewingConnected.SewingForest.SinglePolygon forest :=
  let forest := SewingForest.build attached.family.attachment.indexed.triangulation.faces
  ⟨forest, SewingConnected.SewingForest.singlePolygon_of_paths forest
    (edgeOccurrences_nodup attached coordinates) (dualRoot attached)
    (dual_paths attached coordinates internal locations contacts)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
