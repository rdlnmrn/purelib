module

import Purelib.Curves.Superelliptic.Branches.Closure.Compact.Sources
public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Surface.DiskClosure.Dual
import Purelib.Topology.Surface.DiskClosure.Extend
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original finite contacts in the compact closed surface -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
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
  {perimeter : attached.Perimeter}

/-- Read the same signed contact under an injective relabelling of the actual face projections. -/
private def readCompactContact {original compact count : Nat}
    {ambientFaces : Fin count → OrientedTriangle original} {compactFaces : Fin count → OrientedTriangle compact}
    (originalLabel : Fin compact → Fin original) (injective : Function.Injective originalLabel)
    (contact : SourceContact ambientFaces)
    (projected : ∀ edge : SourceEdge count,
      (edge.project compactFaces).map originalLabel = edge.project ambientFaces) : SourceContact compactFaces := by
  let left := contact.left
  let right := contact.right
  have reversed := VertexSewing.OrientedEdge.map_reverse originalLabel (left.project compactFaces)
  exact ⟨left, right, VertexSewing.OrientedEdge.map_injective originalLabel injective
    ((projected right).trans (contact.opposite.trans
      ((congrArg OrientedEdge.reverse (projected left)).symm.trans reversed.symm)))⟩

set_option cleanup.letToHave false in
/-- Include the original finite contact, with both directed sides, in the compact closed surface.

The two sides keep their original face prefix positions and ordered
corners. The exact original active-label injection transports the
opposite projected incidence into the compact closed triangulation.
-/
public def compactClosure_finiteContact (closed : perimeter.Closure)
    (contact : SourceContact attached.1.val.family.attachment.indexed.triangulation.faces) :
    SourceContact (compactClosure closed).faces := by
  let embedded := DiskClosure.embedContact closed contact
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  exact readCompactContact active.original active.original_injective embedded
    (compactFaces := (compactClosure closed).faces) (compactClosure_sourceEdge_project closed)

set_option cleanup.letToHave false in
/-- Both compact sources re-use the original finite source indices and their same ordered corners. -/
public theorem compactClosure_finiteContact_sources (closed : perimeter.Closure)
    (contact : SourceContact attached.1.val.family.attachment.indexed.triangulation.faces) :
    let embedded := compactClosure_finiteContact closed contact
    (embedded.left, embedded.right) =
      (⟨DiskClosure.sourceIndex closed contact.left.source, contact.left.first, contact.left.last⟩,
        ⟨DiskClosure.sourceIndex closed contact.right.source, contact.right.first, contact.right.last⟩) :=
  DiskClosure.embedContact_sources closed contact

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
