module

import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original signed edge at its selected first-return position -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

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

/-- The exact selected component-word position reads the original fine signed edge.

Both sides refer to the same capped vertex inclusion and actual fine incoming
sheet. The bounded address is the one read from the stored complete orbits.
-/
theorem sourcePosition_edge (perimeter : attached.Perimeter) {source : Fin attached.2.1.positions.length}
    {sheet : Fin sheets} (located : perimeter.SourcePosition source sheet) :
    let position := located.val
    let packet := perimeter.decomposition.components[position.1.val]'position.1.isLt
    let index := perimeter.componentSourcePosition packet position.2 source
    (perimeter.componentWord packet).get index = VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (fineRealized.identified.occurrenceEdge (attached.2.2.get source) sheet) := by
  let position := located.val
  let packet := perimeter.decomposition.components[position.1.val]'position.1.isLt
  let occurrence := attached.2.2.get source
  let edge := fun label => VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
    (fineRealized.identified.occurrenceEdge occurrence label)
  have selected : (perimeter.incoming.values source).forward (packet.2.get position.2) = sheet := located.property
  exact (perimeter.componentWord_get_source packet position.2 source).trans (congrArg edge selected)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
