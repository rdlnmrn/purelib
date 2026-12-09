module

import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Meetings of the original fine outer component edges -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing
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
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Consecutive positions of the original cyclic component word meet at the same ordinary vertex.

The retained rounds and source positions determine the directed edges at
their actual incoming sheets. The original inclusion into the cap mesh
preserves this vertex, including at the closing seam of the component.
-/
theorem componentMeetingVertex (perimeter : attached.Perimeter) (component : perimeter.Component)
    (firstRound lastRound : Fin component.2.labels.length) (firstSource lastSource : Fin attached.2.1.positions.length)
    (next : cyclicSuccessor (perimeter.componentWord_positive component)
      (perimeter.componentSourcePosition component firstRound firstSource) =
        perimeter.componentSourcePosition component lastRound lastSource) :
    let firstSheet := (perimeter.incoming.values firstSource).forward (component.2.get firstRound)
    let lastSheet := (perimeter.incoming.values lastSource).forward (component.2.get lastRound)
    (fineRealized.identified.occurrenceEdge (attached.2.2.get firstSource) firstSheet).finish =
      (fineRealized.identified.occurrenceEdge (attached.2.2.get lastSource) lastSheet).start := by
  let first := attached.2.2.get firstSource
  let last := attached.2.2.get lastSource
  let firstSheet := (perimeter.incoming.values firstSource).forward (component.2.get firstRound)
  let lastSheet := (perimeter.incoming.values lastSource).forward (component.2.get lastRound)
  let firstEdge := fineRealized.identified.occurrenceEdge first firstSheet
  let lastEdge := fineRealized.identified.occurrenceEdge last lastSheet
  let word := perimeter.componentWord component
  let firstIndex := perimeter.componentSourcePosition component firstRound firstSource
  let lastIndex := perimeter.componentSourcePosition component lastRound lastSource
  have outgoing := congrArg OrientedEdge.finish (perimeter.componentWord_get_source component firstRound firstSource)
  have incoming := congrArg OrientedEdge.start (perimeter.componentWord_get_source component lastRound lastSource)
  have consecutive : (word.get firstIndex).finish = (word.get lastIndex).start := by
    obtain ⟨_, path⟩ := perimeter.componentWord_endpoints component
    exact (path.closed_successor (perimeter.componentWord_positive component) firstIndex).trans
      (congrArg (fun index => (word.get index).start) next)
  have joined : firstEdge.finish.castAdd caps.counts.total = lastEdge.start.castAdd caps.counts.total :=
    outgoing.symm.trans (consecutive.trans incoming)
  have read : firstEdge.finish.val = lastEdge.start.val :=
    congrArg (fun index : Fin (fineRealized.vertices.count + caps.counts.total) => index.val) joined
  exact Fin.eq_of_val_eq read

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
