module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Topology.Surface.DiskClosure.Rim.Contacts
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices
import Purelib.Data.Rat.Fraction

/-! # Native signed sources of original infinity disk rim positions -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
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

/-- The saved rim position reads the original signed fine source at its retained incoming sheet.

The position is decoded in the actual return component. Its round and
fine source select the incoming sheet from the same original table.
-/
public theorem componentWordAt_native_source (perimeter : attached.Perimeter)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
    (perimeter.componentWordAt component).get position =
      VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        (fineRealized.identified.occurrenceEdge (attached.2.2.get address.val.2) sheet) := by
  let packet := perimeter.decomposition.components.get component
  let address := perimeter.componentSourceAt packet position
  exact (congrArg (perimeter.componentWord packet).get address.property).symm.trans
    (perimeter.componentWord_get_source packet address.val.1 address.val.2)

/-- Equal original rim readings identify the same signed disk source.

The retained frame start identifies the actual component and bounded
position. This transports both ordered rim corners through that one slot.
-/
public theorem rimSource_eq_of_word_read (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {first last : Fin perimeter.decomposition.components.length}
    (before : Fin (perimeter.componentWordAt first).length) (after : Fin (perimeter.componentWordAt last).length)
    (same : (perimeter.componentWordAt first).get before = (perimeter.componentWordAt last).get after) :
    closed.rimSource first before = closed.rimSource last after := by
  have owner := perimeter.componentWordAt_start_owner (congrArg OrientedEdge.start same)
  cases owner.1
  exact congrArg (closed.rimSource first) (Fin.ext owner.2)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
