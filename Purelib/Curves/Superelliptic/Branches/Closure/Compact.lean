module

import Purelib.Curves.Superelliptic.Branches.Closure.CompactEuler
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Active
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Polygon.Stokes.ActiveVertices.Compact
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Geometry.Rational.Box.Basic

/-! # Compact triangulation of the original closed capped frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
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

/-- Read the original compact anchor in the retained branch-capped frame. -/
private def cappedAnchor (attached : FrameAttachment fineRealized caps) :
    Fin attached.1.val.family.attachment.triangles.length :=
  FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count
    attached.1.val.family attached.anchorFace

/-- Include that same original anchored face into the closed infinity attachment. -/
private def closedAnchor (closed : perimeter.Closure) : Fin closed.2.val.attachment.triangles.length :=
  FamilyPreparation.sourceIndex attached.1.val.family.attachment.triangles.length
    perimeter.decomposition.components.length closed.2.val (cappedAnchor attached)

/-- Compact the exact retained closed attachment to its original active vertex labels.

The anchor is carried through the original branch-cap and infinity disk
source-face inclusions. The active census and compact relabeling preserve
the original closed attachment's face order.
-/
public def compactClosure (closed : perimeter.Closure) :
    Triangulation closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length
      closed.2.val.attachment.triangles.length :=
  closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.compact (closedAnchor closed)

/-- The compact incidence of this same infinity attachment has empty boundary. -/
public theorem compactClosure_boundary (closed : perimeter.Closure) : (compactClosure closed).boundary = [] := by
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  have empty := (active.compact_boundary (closedAnchor closed)).trans (closure_boundary closed)
  exact List.eq_nil_of_length_eq_zero
    ((Map.length_map (OrientedEdge.map active.original) (compactClosure closed).boundary).symm.trans
      (congrArg List.length empty))

/-- Recover the original ordered triangle at the same compact source position. -/
public theorem compactClosure_face (closed : perimeter.Closure) (face : Fin closed.2.val.attachment.triangles.length) :
    ((compactClosure closed).faces face).map
      closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
      closed.2.val.attachment.indexed.triangulation.faces face :=
  closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.compact_face (closedAnchor closed) face

/-- The compact closed incidence adds one per original disk to the actual compact branch-capped incidence.

The old compaction's retained readback supplies its exact capped active
labels and anchor. The new compaction uses the same included anchor and
the existing compact Euler comparison for the supplied disk closure.
-/
public theorem compactClosure_eulerCharacteristic_eq (closed : perimeter.Closure) :
    let active := FrameAttachment.prepareActiveIncidence attached (FrameAttachment.anchorFace attached)
    (compactClosure closed).eulerCharacteristic = active.2.2.2.val.eulerCharacteristic +
      (perimeter.decomposition.components.length : Int) := by
  let active := FrameAttachment.prepareActiveIncidence attached (FrameAttachment.anchorFace attached)
  let after := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  have old := congrArg (fun mesh => mesh.eulerCharacteristic) active.2.2.2.property
  have delta := closure_compact_eulerCharacteristic_eq closed active.2.1 after
    (cappedAnchor attached) (closedAnchor closed)
  exact delta.trans
    (congrArg (· + (perimeter.decomposition.components.length : Int)) old.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
